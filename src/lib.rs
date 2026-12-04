//! Lithe compiler: functional state transitions, imperative syntax, effects after storage is written.
//!
//! [`compile`] builds every contract an entry file defines. Imports are read through
//! [`Sources`]: the file system, or files held in memory. The standard library (`std/...`) is
//! built into the compiler and works with both.
//!
//! ```
//! use std::path::Path;
//! use lithe::{AbiItem, Options, Sources, StateMutability};
//!
//! let sources = Sources::memory([
//!     ("lib/math.lithe", "pure function twice(const n : uint) : uint is n + n\n"),
//!     (
//!         "counter.lithe",
//!         "import \"./lib/math\";\n\
//!          storage is record { count : uint; }\n\
//!          external function bump(const n : uint) is { storage.count := storage.count + twice(n); }\n",
//!     ),
//! ]);
//! let output = lithe::compile(&sources, Path::new("counter.lithe"), &Options::default())?;
//! let counter = output.single()?;
//! assert!(!counter.bytecode.is_empty());
//!
//! let AbiItem::Function(bump) = &counter.abi.items[0] else { panic!() };
//! assert_eq!(bump.name, "bump");
//! assert_eq!(bump.state_mutability, StateMutability::NonPayable);
//! assert!(counter.abi.to_json().contains("\"name\": \"bump\""));
//! # Ok::<(), Vec<lithe::Error>>(())
//! ```
//!
//! [`Sources::disk`] reads from the file system, and resolves imports as the `lithe` command does.
//! A failed [`compile`] returns an [`Error`] for each contract that fails. [`Output::single`] is for
//! an entry file that must define exactly one contract.
//!
//! The ABI is typed: [`Abi`] lists its items in the order its JSON has them, and
//! [`Abi::to_json`] prints that JSON. The other functions take the same `sources` and entry
//! path, and return what the matching `lithe` command prints: [`abi_tree`], [`footprint`],
//! [`analysis`], [`errors`], [`specs`], [`facets`], [`stubs`], [`storage_layout`],
//! [`storage_diff`], [`upgrade_check`], and [`upgrade_plan`]. [`compile_dir`] and [`abi_dir`]
//! write Foundry-style artifacts.

/// Where a build's time went, for `lithe compile --timings`: each phase's time summed over
/// every build and thread since `enable`, and the wall time since then. A build inside
/// another's phase, as of a contract the code creates, counts under both.
pub mod timings {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
    use std::sync::OnceLock;
    use std::time::{Duration, Instant};

    #[derive(Clone, Copy)]
    pub(crate) enum Phase {
        Load,
        Check,
        Dispatch,
        Lower,
        DeadCode,
        Emit,
        Optimize,
        Outline,
        Assemble,
        Creation,
    }

    const NAMES: [&str; 10] = [
        "load", "check", "dispatch", "lower", "dce", "emit", "optimize", "outline", "assemble",
        "creation",
    ];
    static ON: AtomicBool = AtomicBool::new(false);
    static NANOS: [AtomicU64; 10] = [const { AtomicU64::new(0) }; 10];
    static START: OnceLock<Instant> = OnceLock::new();

    /// Starts the clock. Nothing reads one before this: the browser's build has none.
    pub fn enable() {
        START.get_or_init(Instant::now);
        ON.store(true, Relaxed);
    }

    pub(crate) fn on() -> bool {
        ON.load(Relaxed)
    }

    pub(crate) fn add(phase: Phase, took: Duration) {
        NANOS[phase as usize].fetch_add(took.as_nanos() as u64, Relaxed);
    }

    thread_local! {
        /// The phases this thread has a span open for, a bit each.
        static OPEN: std::cell::Cell<u16> = const { std::cell::Cell::new(0) };
    }

    /// Adds the time until it drops to `phase`.
    pub(crate) struct Span(Option<Instant>, Phase);

    /// A span inside another of its phase counts nothing: checking a composed program
    /// checks again, and that time is the outer span's already.
    pub(crate) fn span(phase: Phase) -> Span {
        let bit = 1 << phase as u16;
        let outermost = on() && OPEN.get() & bit == 0;
        if outermost {
            OPEN.set(OPEN.get() | bit);
        }
        Span(outermost.then(Instant::now), phase)
    }

    impl Drop for Span {
        fn drop(&mut self) {
            if let Some(start) = self.0 {
                OPEN.set(OPEN.get() & !(1 << self.1 as u16));
                add(self.1, start.elapsed());
            }
        }
    }

    /// `[time] load=..ms check=..ms ... total=..ms`: every phase, always in this order.
    pub fn line() -> String {
        let ms = |nanos: u64| format!("{:.2}ms", nanos as f64 / 1e6);
        let phases: Vec<String> = NAMES
            .iter()
            .zip(&NANOS)
            .map(|(name, nanos)| format!("{name}={}", ms(nanos.load(Relaxed))))
            .collect();
        let total = START
            .get()
            .map_or(0, |start| start.elapsed().as_nanos() as u64);
        format!("[time] {} total={}", phases.join(" "), ms(total))
    }

    /// The line names every phase once, in order, whatever was built.
    #[test]
    fn line_names_every_phase() {
        enable();
        let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("bench/counter.lithe");
        crate::compile(&crate::Sources::disk(), &file, &crate::Options::default()).expect("builds");
        let line = line();
        let mut rest = line.strip_prefix("[time] ").expect("the prefix");
        for name in NAMES.iter().chain(&["total"]) {
            let (key, value) = rest.split_once(' ').unwrap_or((rest, ""));
            let ms = key
                .strip_prefix(&format!("{name}="))
                .and_then(|v| v.strip_suffix("ms"));
            assert!(
                ms.is_some_and(|v| v.parse::<f64>().is_ok()),
                "{name} in {line}"
            );
            rest = value;
        }
        assert!(rest.is_empty() && !line.contains("check=0.00ms"), "{line}");
    }
}

mod asm;
mod ast;
mod check;
mod config;
mod format;
mod gen;
#[cfg(test)]
mod hash;
mod index;
mod keccak;
mod lex;
mod lint;
mod modules;
mod packages;
mod parse;
mod proof_cache;
mod prove;
mod resolve;
mod route;
mod spec;
mod split;
mod word;

use std::fmt;
use std::path::{Path, PathBuf};

pub use config::{build_options, format_width, set_build_option, BUILD_KEYS, DEFAULT_WIDTH};
pub use format::{add_use, format_source};
pub use index::{Completion, Def, File, Index, Kind, Ref, Signature, Span};
pub use lint::{lint_paths, lithe_files, Lint};
pub use modules::{import_path, ModuleCache, Sources};
pub use packages::{add, install, packages, Add};
pub use proof_cache::prove_cached;
pub use prove::{serve_if_child, Proof, ProveOptions};
pub use route::{
    Abi, AbiError, AbiFormat, AbiItem, Constructor, Event, EventParam, Fallback, Function, Param,
    Receive, StateMutability,
};
pub use split::{cache_dir, EvmVersion, Options, DEPLOYER, SIZE_LIMIT};

/// Whether `path` is an import path: `std/`, `./`, `../`, or a package, and lowercase names.
pub fn is_module_path(path: &str) -> bool {
    parse::module_path(path)
}

/// The standard library's modules, as an import names them: `std/token/erc20`.
pub fn std_modules() -> Vec<&'static str> {
    modules::STD
        .iter()
        .map(|(path, _)| *path)
        .filter(|path| !path.ends_with(".spec.lithe"))
        .filter_map(|path| path.strip_suffix(".lithe"))
        .collect()
}

/// The text of the standard library module an import names.
pub fn std_text(import: &str) -> Option<&'static str> {
    modules::std_source(&Path::new(modules::STD_ROOT).join(format!("{import}.lithe")))
}

/// A compile error at a 1-based line and column of `file`. Line 0 has no place in the source.
///
/// It prints as `file:line:column: message`, with the file relative to the working directory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    /// The file the error is in, as the compiler read it: canonical on disk, as given in
    /// memory. `None` for an error about no one file.
    pub file: Option<String>,
    pub line: u32,
    pub column: u32,
    pub message: String,
    /// The errors the parser found in the same file after this one, having carried on past
    /// each broken statement. Empty for an error that is the only one.
    pub more: Vec<Error>,
}

impl Error {
    /// Places the error in `file`, unless it already has one.
    pub(crate) fn in_file(mut self, file: &str) -> Self {
        if self.file.is_none() && !file.is_empty() {
            self.file = Some(file.to_string());
        }
        self.more = self.more.into_iter().map(|err| err.in_file(file)).collect();
        self
    }

    /// This error, then the ones the parser found after it.
    pub fn chain(&self) -> impl Iterator<Item = &Error> {
        std::iter::once(self).chain(&self.more)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(file) = &self.file {
            write!(f, "{}:", shown_path(file))?;
            if self.line == 0 {
                f.write_str(" ")?;
            }
        }
        if self.line == 0 {
            f.write_str(&self.message)
        } else {
            write!(f, "{}:{}: {}", self.line, self.column, self.message)
        }
    }
}

/// `file` as a diagnostic names it: relative to the working directory, and `std/...` for the
/// standard library.
pub(crate) fn shown_path(file: &str) -> String {
    let path = Path::new(file);
    if let Ok(rel) = path.strip_prefix(modules::STD_ROOT) {
        return rel.display().to_string();
    }
    if !path.is_absolute() {
        return file.to_string();
    }
    let Some(cwd) = std::env::current_dir()
        .ok()
        .and_then(|cwd| cwd.canonicalize().ok())
    else {
        return file.to_string();
    };
    let shared = path
        .components()
        .zip(cwd.components())
        .take_while(|(a, b)| a == b)
        .count();
    // Only the root in common: the absolute path reads better than a climb to `/`.
    if shared <= 1 {
        return file.to_string();
    }
    let mut rel = PathBuf::new();
    for _ in shared..cwd.components().count() {
        rel.push("..");
    }
    rel.extend(path.components().skip(shared));
    rel.display().to_string()
}

impl std::error::Error for Error {}

impl From<Error> for Vec<Error> {
    fn from(mut err: Error) -> Self {
        let more = std::mem::take(&mut err.more);
        std::iter::once(err).chain(more).collect()
    }
}

/// Every contract an entry file defines, with the files it imports read from `sources`. Every
/// contract is built, and the file fails with the errors of each that fails.
pub fn compile(sources: &Sources, entry: &Path, opts: &Options) -> Result<Output, Vec<Error>> {
    let mut prog = modules::load(sources, entry)?;
    if opts.check_specs {
        modules::load_specs(sources, entry, &mut prog)?;
    }
    let several = (!prog.siblings.is_empty()).then(|| check::several_contracts(&prog));
    let mut contracts = Vec::new();
    let mut errors = Vec::new();
    for unit in modules::split_units(prog) {
        let name = artifact_contract_name(&unit, entry);
        let origin = unit.origin.clone();
        match build(sources, entry, unit, &name, opts) {
            Ok(contract) => contracts.push(contract),
            Err(err) => errors.push(err.in_file(&origin)),
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(Output { contracts, several })
}

/// The contracts an entry file defines, in the order it declares them.
pub struct Output {
    pub contracts: Vec<Contract>,
    several: Option<Error>,
}

impl Output {
    /// The entry file's only contract. A file that defines several has no one bytecode.
    pub fn single(self) -> Result<Contract, Vec<Error>> {
        match self.several {
            Some(err) => Err(vec![err]),
            None => Ok(self
                .contracts
                .into_iter()
                .next()
                .expect("a file has a contract")),
        }
    }
}

/// A compiled contract: its code, its ABI, and how to deploy it.
pub struct Contract {
    pub name: String,
    /// The creation code. For a split contract, the router's.
    pub bytecode: Vec<u8>,
    pub deployed_bytecode: Vec<u8>,
    /// Where the creation code writes each immutable into `deployed_bytecode`: its id and
    /// the `(start, length)` of each place, as Solidity's `immutableReferences`.
    pub immutable_references: Vec<(String, Vec<(usize, usize)>)>,
    pub abi: Abi,
    /// Each external's signature and selector.
    pub method_identifiers: Vec<(String, [u8; 4])>,
    /// What to deploy first, when the contract is split or creates one that is.
    pub plan: Option<Plan>,
    /// Deferred calls that can re-enter an unprotected entry, and other warnings.
    pub warnings: Vec<String>,
    /// Every storage word a field of the contract's storage holds, as `lithe storage`
    /// places them, in domain and field order.
    pub storage: Vec<StorageWord>,
    /// An upgradeable contract's migrations, each with its parameters' names and ABI types,
    /// as `upgradeToAndCall` takes a call to one.
    pub migrations: Vec<(String, Vec<(String, String)>)>,
    split: split::Split,
}

/// A word of storage a field holds, or part of one when fields share a slot. A field
/// held in several words has one of these for each, in order.
pub struct StorageWord {
    /// The field as code names it: `storage.count`, `ERC20.storage.erc20.balances`.
    pub field: String,
    pub ty: String,
    pub slot: [u8; 32],
    /// Where the field sits in the slot, in bytes from the low end.
    pub offset: u8,
    pub bytes: u8,
}

/// The transactions that deploy a contract, in order: each facet through the `CREATE2`
/// factory, then the router. A facet already on the chain is skipped when deploying.
pub struct Plan {
    pub deployer: [u8; 20],
    pub facets: Vec<Facet>,
    /// An upgradeable router is created through the factory too, so its address is known.
    pub router: Option<[u8; 20]>,
}

pub struct Facet {
    pub name: String,
    pub address: [u8; 20],
    pub bytecode: Vec<u8>,
    pub deployed_bytecode: Vec<u8>,
    pub abi: Abi,
    pub method_identifiers: Vec<(String, [u8; 4])>,
}

impl Contract {
    /// The deployment plan as JSON, what `lithe compile` prints for it.
    pub fn plan_json(&self) -> Option<String> {
        let plan = self.plan.as_ref()?;
        Some(plan_json(plan, &self.bytecode, None))
    }

    /// `note: ...` when the contract runs modules from their facets.
    pub fn note(&self) -> Option<String> {
        let facets = &self.split.facets;
        if facets.is_empty() {
            return None;
        }
        let names: Vec<String> = facets.iter().map(|f| format!("`{}`", f.name)).collect();
        let one = facets.len() == 1;
        Some(format!(
            "note: `{}` runs {} from {} facet{}",
            self.name,
            names.join(", "),
            if one { "its" } else { "their" },
            if one { "" } else { "s" }
        ))
    }
}

fn build(
    sources: &Sources,
    entry: &Path,
    prog: ast::Program,
    name: &str,
    opts: &Options,
) -> Result<Contract, Error> {
    let mut notes = Vec::new();
    let mut plain = None;
    let checked = if opts.check_specs {
        let specs = spec::check(prog.clone(), opts.evm)?;
        if !prog.facets.is_empty() {
            plain = Some(check::check(prog.clone(), opts.evm)?);
        }
        let instrumented = spec::instrument(prog, &specs)?;
        notes = instrumented.warnings;
        check::check(instrumented.prog, opts.evm)?
    } else {
        // A spec block builds nothing, but a wrong one fails the build as a type error does.
        if spec::has_specs(&prog) {
            spec::check(prog.clone(), opts.evm)?;
        }
        check::check(prog, opts.evm)?
    };
    let abi = route::abi(&checked)?;
    let method_identifiers = route::method_ids(&checked)?;
    let split = split::build_from(&checked, plain.as_ref().unwrap_or(&checked), name, opts)?;
    let prerequisites = split.prerequisites();
    let plan = (!prerequisites.is_empty()).then(|| Plan {
        deployer: opts.deployer,
        facets: prerequisites
            .into_iter()
            .map(|facet| Facet {
                name: facet.name,
                address: facet.address,
                bytecode: facet.init,
                deployed_bytecode: facet.runtime,
                abi: facet.abi,
                method_identifiers: facet.methods,
            })
            .collect(),
        router: checked
            .prog
            .upgradeable
            .then(|| split::create2(&opts.deployer, &split.creation)),
    });
    Ok(Contract {
        name: name.to_string(),
        bytecode: split.creation.clone(),
        deployed_bytecode: split.runtime.clone(),
        immutable_references: split.immutables.clone(),
        abi,
        method_identifiers,
        plan,
        warnings: notes
            .into_iter()
            .chain(warnings_of(sources, entry, &checked))
            .chain(split.warnings.iter().cloned())
            .collect(),
        storage: storage_words(&checked.layout),
        migrations: migrations(&checked)?,
        split,
    })
}

fn warnings_of(sources: &Sources, entry: &Path, checked: &check::Checked) -> Vec<String> {
    let mut notes = route::reentry_notes(checked);
    notes.extend(checked.warnings.iter().cloned());
    let own = sources
        .canonicalize(entry)
        .unwrap_or_else(|_| entry.to_path_buf())
        .display()
        .to_string();
    lint::unsilenced(sources, entry, notes)
        .iter()
        .map(|note| check::format_note(note, &own))
        .collect()
}

fn checked(sources: &Sources, entry: &Path) -> Result<check::Checked, Error> {
    check::check(modules::load(sources, entry)?, evm_near(entry))
}

/// The fork the nearest `lithe.toml` builds for.
fn evm_near(entry: &Path) -> EvmVersion {
    build_options(entry)
        .map(|opts| opts.evm)
        .unwrap_or_default()
}

/// The ABI needs the checked program, not its code: a contract over the size limit that
/// can't be split still has one.
pub fn abi(sources: &Sources, entry: &Path) -> Result<Abi, Error> {
    checked(sources, entry)
        .and_then(|checked| route::abi(&checked))
        .map_err(|err| match interface_abis(sources, entry) {
            Ok(abis) if err.message == route::NO_ENTRIES && !abis.is_empty() => Error {
                message: format!(
                    "{}\n\nname one of the file's interfaces with --interface: {}",
                    err.message,
                    interface_names(&abis)
                ),
                ..err
            },
            _ => err,
        })
}

/// The name of the contract `entry` declares, or of the file when it names none, as its
/// artifacts are named.
pub fn contract_name(sources: &Sources, entry: &Path) -> Result<String, Error> {
    Ok(artifact_contract_name(
        &modules::load(sources, entry)?,
        entry,
    ))
}

/// The ABI of each interface `entry` declares, by name, whether or not it declares a contract:
/// at the top of the file, or in the body of any of its contracts. Every contract, and every
/// module of the file, that implements an interface adds the events and errors of its
/// entrypoints for it.
pub fn interface_abis(sources: &Sources, entry: &Path) -> Result<Vec<(String, Abi)>, Error> {
    let prog = modules::load(sources, entry)?;
    let origin = prog.origin.clone();
    let evm = evm_near(entry);
    let methods: Vec<Vec<&str>> = std::iter::once(&prog)
        .chain(&prog.siblings)
        .flat_map(|unit| &unit.interfaces)
        .filter(|iface| iface.origin == origin && !iface.methods.is_empty())
        .map(|iface| iface.methods.iter().map(|m| m.name.as_str()).collect())
        .collect();
    // A facet drops what its contract's file declares outside modules, but here that file is
    // the modules' own, whose errors and events they name.
    let alone = ast::Program {
        origin: String::new(),
        ..prog.clone()
    };
    // Only a module whose externals could dispatch all of some interface is checked alone.
    // simplify: one whose facet fails to check adds nothing; its errors show where it is used.
    let facets: Vec<check::Checked> = prog
        .modules
        .iter()
        .filter(|decl| decl.origin == origin && decl.params.is_empty())
        .filter(|decl| {
            methods.iter().any(|names| {
                names.iter().all(|name| {
                    decl.funcs.iter().any(|f| {
                        f.name == *name
                            && matches!(f.kind, ast::ItemKind::Entry | ast::ItemKind::View)
                    })
                })
            })
        })
        .filter_map(|decl| {
            check::check_in(split::facet_program(&alone, &decl.name, &[]), false, evm).ok()
        })
        .collect();
    let mut abis: Vec<(String, (u32, u32), Abi)> = Vec::new();
    for unit in modules::split_units(prog) {
        let checked = check::check_in(unit, false, evm)?;
        for (name, at, abi) in route::interface_abis(&checked, &origin, &facets)? {
            let Some((_, first, have)) = abis.iter_mut().find(|(have, ..)| *have == name) else {
                abis.push((name, at, abi));
                continue;
            };
            if *first != at {
                return Err(error(
                    at.0,
                    at.1,
                    format!(
                        "interface `{name}` is also declared at {}:{}; interfaces of one file need distinct names for their ABIs",
                        first.0, first.1
                    ),
                ));
            }
            route::merge_abi(&mut have.items, abi.items);
        }
    }
    Ok(abis.into_iter().map(|(name, _, abi)| (name, abi)).collect())
}

/// The ABI of the interface `name` that `entry` declares.
pub fn interface_abi(sources: &Sources, entry: &Path, name: &str) -> Result<Abi, Error> {
    let abis = interface_abis(sources, entry)?;
    let known = match interface_names(&abis) {
        names if names.is_empty() => "none".to_string(),
        names => names,
    };
    abis.into_iter()
        .find(|(have, _)| have == name)
        .map(|(_, abi)| abi)
        .ok_or_else(|| {
            error(
                1,
                1,
                format!("no interface `{name}`; the file declares {known}"),
            )
        })
}

fn interface_names(abis: &[(String, Abi)]) -> String {
    abis.iter()
        .map(|(name, _)| format!("`{name}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

pub fn warnings(sources: &Sources, entry: &Path) -> Result<Vec<String>, Error> {
    Ok(warnings_of(sources, entry, &checked(sources, entry)?))
}

/// Each entrypoint's dispatch tree, with the facet it runs in when the contract is split.
pub fn abi_tree(sources: &Sources, entry: &Path, opts: &Options) -> Result<String, Error> {
    let prog = modules::load(sources, entry)?;
    let name = artifact_contract_name(&prog, entry);
    let checked = check::check(prog, opts.evm)?;
    let parts = part_names(&checked, &name, opts)?;
    Ok(route::render(&checked, parts.as_ref()))
}

/// Where each selector runs, `router` or a facet's module, when the contract is split.
/// Inspection reports what it can: code that does not build has no facets to show.
fn part_names(
    checked: &check::Checked,
    name: &str,
    opts: &Options,
) -> Result<Option<std::collections::HashMap<[u8; 4], String>>, Error> {
    let Ok(built) = split::build(checked, name, opts) else {
        return Ok(None);
    };
    if built.facets.is_empty() {
        return Ok(None);
    }
    let mut out = std::collections::HashMap::new();
    for entry in &built.entries {
        out.insert(entry.sel, "router".to_string());
    }
    for entry in &built.routed {
        out.insert(entry.sel, split::label(&entry.group, name));
    }
    Ok(Some(out))
}

/// What an editor shows for unsaved `src` at `path`.
pub struct Analysis {
    /// The first error. [`analyze_frontend`] leaves out those only code generation finds.
    pub error: Option<Error>,
    /// What `lithe lint` reports for the file, once every contract in it checks.
    pub lints: Vec<Lint>,
    /// What each name refers to, when at least one of the file's contracts checks.
    pub index: Option<Index>,
}

/// Checks every contract `src` defines and builds it, as `lithe compile directory` does,
/// with the build options the nearest `lithe.toml` sets.
pub fn analyze(path: &Path, src: &str) -> Analysis {
    ModuleCache::new().analyze_full(path, src)
}

/// [`analyze`] without the build, so what an editor runs on a keystroke generates no code.
pub fn analyze_frontend(path: &Path, src: &str) -> Analysis {
    ModuleCache::new().analyze_frontend(path, src)
}

impl ModuleCache {
    /// [`analyze_frontend`] with this session's parsed and checked programs.
    pub fn analyze_frontend(&self, path: &Path, src: &str) -> Analysis {
        analyze_in(path, src, Pass::Frontend, self).0
    }

    /// [`analyze`] with this session's parsed and checked programs.
    pub fn analyze_full(&self, path: &Path, src: &str) -> Analysis {
        analyze_in(path, src, Pass::Full, self).0
    }

    /// [`analyze_frontend`] without the index, and whether [`ModuleCache::index`] would
    /// return one for `src`: an editor needs the index only once it is asked a question.
    pub fn analyze_edit(&self, path: &Path, src: &str) -> (Analysis, bool) {
        analyze_in(path, src, Pass::Edit, self)
    }

    /// The index [`analyze_frontend`] returns for `src`, without linting it again.
    pub fn index(&self, path: &Path, src: &str) -> Option<Index> {
        analyze_in(path, src, Pass::Index, self).0.index
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Pass {
    Edit,
    Index,
    Frontend,
    Full,
}

/// The analysis `pass` asks for, and whether the file has anything to index.
fn analyze_in(path: &Path, src: &str, pass: Pass, cache: &ModuleCache) -> (Analysis, bool) {
    let (opts, mut failed) = match build_options(path) {
        Ok(opts) => (opts, None),
        Err(err) => (Options::default(), Some(err)),
    };
    let sources = Sources::disk();
    let mut touched = Vec::new();
    let loaded = modules::load_in(
        &sources,
        path,
        Some(src),
        Some(cache),
        opts.evm,
        &mut touched,
    );
    let prog = match loaded {
        Ok(prog) => prog,
        Err(err) => {
            let analysis = Analysis {
                error: Some(err),
                lints: Vec::new(),
                index: None,
            };
            return (analysis, false);
        }
    };
    let fingerprint = modules::fingerprint(&touched);
    let units = modules::split_units(prog);
    let root = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    // What only code generation finds in a unit that checks.
    let build_error = |unit: &ast::Program| {
        let name = artifact_contract_name(unit, path);
        build(&sources, path, unit.clone(), &name, &opts)
            .err()
            .filter(|err| err.message != route::NO_ENTRIES || !declares_no_contract(src))
    };
    // The lints and the index of the units that checked. Lint checks for the default fork,
    // so it takes these units as checked only when they were checked for it.
    let report = |checked: &[check::Checked], all: bool| {
        let reuse = if opts.evm == EvmVersion::default() {
            checked
        } else {
            &[]
        };
        let lints = if pass != Pass::Index && all {
            lint::lint_source(src, path, units.clone(), reuse).unwrap_or_default()
        } else {
            Vec::new()
        };
        let indexable = !checked.is_empty();
        let index = (pass != Pass::Edit && indexable)
            .then(|| index::build(&root.display().to_string(), src, checked));
        (lints, index, indexable)
    };
    let known = cache.with_checked(&root, fingerprint, opts.evm, |checked| {
        report(checked, true)
    });
    let (lints, index, indexable) = match known {
        Some(known) => {
            if pass == Pass::Full {
                failed = failed.or_else(|| units.iter().find_map(build_error));
            }
            known
        }
        None => {
            let mut checked = Vec::new();
            for unit in &units {
                #[cfg(test)]
                cache.note_check();
                match check::check_in(unit.clone(), false, opts.evm) {
                    Ok(unit_checked) => {
                        if pass == Pass::Full && failed.is_none() {
                            failed = build_error(unit);
                        }
                        checked.push(unit_checked);
                    }
                    Err(err) => {
                        failed.get_or_insert(err);
                    }
                }
            }
            let all = checked.len() == units.len();
            let found = report(&checked, all);
            if all {
                cache.store_checked(&root, fingerprint, opts.evm, checked);
            }
            found
        }
    };
    let analysis = Analysis {
        error: failed,
        lints,
        index,
    };
    (analysis, indexable)
}

/// Each external function's footprint: its writes, events, deferred calls, and errors, with
/// the facet each entrypoint runs in when the contract is split.
pub fn footprint(sources: &Sources, entry: &Path, opts: &Options) -> Result<String, Error> {
    let prog = modules::load(sources, entry)?;
    let name = artifact_contract_name(&prog, entry);
    let checked = check::check(prog, opts.evm)?;
    let parts = part_names(&checked, &name, opts)?;
    Ok(route::render_footprints(&checked, parts.as_ref()))
}

/// Footprints as JSON, with each state access marked `storage` or `transient`.
pub fn analysis(sources: &Sources, entry: &Path) -> Result<String, Error> {
    Ok(route::render_analysis(&checked(sources, entry)?))
}

pub fn errors(sources: &Sources, entry: &Path) -> Result<String, Error> {
    route::render_errors(&checked(sources, entry)?)
}

/// Proves the contract's invariants against its code, phase by phase, with Z3: the entry file's
/// specs and its `.spec.lithe`'s.
///
/// A file of modules, with no contract, is proved as a contract that uses each of them and
/// exposes all their external functions.
///
/// Its solvers run as this program started again, which serves as one only when its `main`
/// calls [`serve_if_child`] first.
pub fn prove(sources: &Sources, entry: &Path, opts: &ProveOptions) -> Result<Proof, Error> {
    let mut prog = modules::load(sources, entry)?;
    if let Some((path, src)) = module_contract(sources, entry, &prog)? {
        let sources = sources.with(path.clone(), src);
        return prove(&sources, &path, opts);
    }
    let build_prog = prog.clone();
    modules::load_specs(sources, entry, &mut prog)?;
    if !prog.siblings.is_empty() {
        return Err(check::several_contracts(&prog));
    }
    if opts.source {
        return prove::prove_source(&spec::check(prog, evm_near(entry))?, opts);
    }
    let (specs, built) = bytecode_of(sources, entry, prog, build_prog, opts)?;
    prove::prove_bytecode(&specs, &built, opts)
}

/// What `lithe prove` proves of a contract: its specs, and its build.
#[cfg(test)]
pub(crate) fn bytecode_inputs(
    sources: &Sources,
    entry: &Path,
    opts: &ProveOptions,
) -> Result<(spec::Specs, prove::Built), Error> {
    let mut prog = modules::load(sources, entry)?;
    let build_prog = prog.clone();
    modules::load_specs(sources, entry, &mut prog)?;
    bytecode_of(sources, entry, prog, build_prog, opts)
}

/// The specs, and the code a bytecode proof runs: what `lithe build` emits for the same
/// options, with no spec file read.
pub(crate) fn bytecode_of(
    sources: &Sources,
    entry: &Path,
    prog: ast::Program,
    build_prog: ast::Program,
    opts: &ProveOptions,
) -> Result<(spec::Specs, prove::Built), Error> {
    let build_opts = match &opts.build {
        Some(o) => o.clone(),
        None => build_options(entry)?,
    };
    let specs = spec::check(prog, build_opts.evm)?;
    let name = artifact_contract_name(&build_prog, entry);
    gen::certify::certifying(opts.code.is_none());
    let contract = build(sources, entry, build_prog.clone(), &name, &build_opts);
    let certs = gen::certify::take_certs();
    if std::env::var_os("LITHE_PROVE_DEBUG").is_some() {
        for c in &certs.inlines {
            eprintln!("inline {c:?}");
        }
        for c in &certs.guards {
            eprintln!("guard end {c:?}");
        }
    }
    gen::certify::certifying(false);
    let contract = contract?;
    let layout = check::spec_layout(&check::check(build_prog, build_opts.evm)?);
    let given = opts.code.is_some();
    let built = prove::Built {
        creation: contract.bytecode,
        runtime: opts.code.clone().unwrap_or(contract.deployed_bytecode),
        immutables: if given {
            Vec::new()
        } else {
            contract.immutable_references
        },
        given,
        layout,
        loops: certs.loops,
        funcs: certs.funcs,
        inlines: certs.inlines,
        guards: certs.guards,
        lost: certs.lost,
        facets: contract
            .plan
            .iter()
            .flat_map(|plan| &plan.facets)
            .map(|f| prove::BuiltFacet {
                name: f.name.clone(),
                address: f.address,
                init: f.bytecode.clone(),
                runtime: f.deployed_bytecode.clone(),
            })
            .collect(),
        deployer: build_opts.deployer,
    };
    Ok((specs, built))
}

/// For a file of modules, with no contract: a contract beside it that uses each of its
/// modules, after the modules they require, and exposes all their external functions, with
/// each hook they reach skipped.
fn module_contract(
    sources: &Sources,
    entry: &Path,
    prog: &ast::Program,
) -> Result<Option<(PathBuf, String)>, Error> {
    let only_modules = prog.contract_name.is_none()
        && prog.funcs.is_empty()
        && prog.domains.is_empty()
        && prog.exposes.is_empty();
    if !only_modules {
        return Ok(None);
    }
    let canon = sources
        .canonicalize(entry)
        .map_err(|err| error(1, 1, format!("cannot read `{}`: {err}", entry.display())))?;
    let origin = canon.display().to_string();
    let find = |name: &str| prog.modules.iter().find(|decl| decl.name == name);
    let mut order: Vec<&ast::ModuleDecl> = Vec::new();
    fn visit<'a>(
        decl: &'a ast::ModuleDecl,
        find: &dyn Fn(&str) -> Option<&'a ast::ModuleDecl>,
        order: &mut Vec<&'a ast::ModuleDecl>,
    ) {
        if order.iter().any(|seen| seen.name == decl.name) {
            return;
        }
        for req in &decl.requires {
            if let Some(dep) = find(&req.name) {
                visit(dep, find, order);
            }
        }
        order.push(decl);
    }
    for decl in prog.modules.iter().filter(|decl| decl.origin == origin) {
        visit(decl, &find, &mut order);
    }
    if order.is_empty() {
        return Err(error(1, 1, "the file declares no contract and no module"));
    }
    let stem = canon.file_stem().unwrap_or_default().to_string_lossy();
    let import = format!("./{stem}");
    if !parse::module_path(&import) {
        return Err(error(
            1,
            1,
            format!("`{stem}` is not a module name, so no contract can import this file's modules"),
        ));
    }
    // The file's own imports name what its modules' externals raise and take.
    let text = sources
        .read(entry)
        .map_err(|err| error(1, 1, format!("cannot read `{}`: {err}", entry.display())))?;
    let mut src = format!("import \"{import}\";\n");
    for used in parse::parse(&text)?.uses {
        match used.alias {
            Some(alias) => src.push_str(&format!("import \"{}\" as {alias};\n", used.path)),
            None => src.push_str(&format!("import \"{}\";\n", used.path)),
        }
    }
    src.push_str("\ncontract Modules is {\n");
    let mut uses = Vec::new();
    let mut hooks = Vec::new();
    for decl in order {
        if let Some(param) = decl.params.first() {
            return Err(error(
                param.line,
                param.col,
                format!(
                    "module `{}` takes type parameters; prove a contract that uses it",
                    decl.name
                ),
            ));
        }
        // A module another file declares is there for those that require it.
        let used = match exposing(decl).filter(|_| decl.origin == origin) {
            Some((text, _)) => text,
            None => format!("use {}", decl.name),
        };
        uses.push((decl.name.clone(), used));
        // Each hook the contract reaches does nothing.
        for hook in &decl.hooks {
            if hook.ret.is_some() {
                return Err(error(
                    hook.line,
                    hook.col,
                    format!(
                        "module `{}`'s hook `{}` returns a value; prove a contract that implements it",
                        decl.name, hook.name
                    ),
                ));
            }
            hooks.push((decl.name.clone(), hook.name.clone()));
        }
    }
    let path = canon.with_file_name("#modules.lithe");
    loop {
        let mut text = src.clone();
        for (module, used) in &uses {
            text.push_str(used);
            let skipped: Vec<&String> = hooks
                .iter()
                .filter(|(m, _)| m == module)
                .map(|(_, h)| h)
                .collect();
            if skipped.is_empty() {
                text.push_str(if used.ends_with('}') { "\n" } else { ";\n" });
                continue;
            }
            text.push_str(" with {\n");
            for hook in skipped {
                text.push_str(&format!("  hook {hook} is skip;\n"));
            }
            text.push_str("}\n");
        }
        text.push_str("}\n");
        let unused = modules::load(&sources.with(path.clone(), text.clone()), &path)
            .and_then(|prog| check::check(prog, evm_near(entry)))
            .err()
            .and_then(|err| {
                hooks.iter().position(|(module, hook)| {
                    err.message
                        == format!(
                            "no code the contract runs calls `{module}.{hook}`; remove this hook"
                        )
                })
            });
        match unused {
            Some(i) => {
                hooks.remove(i);
            }
            None => return Ok(Some((path, text))),
        }
    }
}

/// The contract's spec blocks, from the entry file and its `.spec.lithe`, checked: each
/// block, and what it claims.
pub fn specs(sources: &Sources, entry: &Path) -> Result<String, Error> {
    let mut prog = modules::load(sources, entry)?;
    if let Some((path, src)) = module_contract(sources, entry, &prog)? {
        return specs(&sources.with(path.clone(), src), &path);
    }
    modules::load_specs(sources, entry, &mut prog)?;
    if !prog.siblings.is_empty() {
        return Err(check::several_contracts(&prog));
    }
    Ok(spec::render(&spec::check(prog, evm_near(entry))?))
}

/// `upgrade` adds the proxy's `upgradeToAndCall`.
fn plan_json(plan: &Plan, router: &[u8], upgrade: Option<(&str, &str)>) -> String {
    let deployer = checksum(&plan.deployer);
    let mut out = String::from("{\n  \"facets\": [");
    let parts = &plan.facets;
    for (i, part) in parts.iter().enumerate() {
        out.push_str(if i == 0 { "\n" } else { ",\n" });
        out.push_str(&format!(
            "    {{\n      \"name\": {},\n      \"address\": \"{}\",\n      \"to\": \"{deployer}\",\n      \"data\": \"0x{}{}\"\n    }}",
            json_string(&part.name),
            checksum(&part.address),
            "00".repeat(32),
            hex(&part.bytecode)
        ));
    }
    out.push_str(if parts.is_empty() { "],\n" } else { "\n  ],\n" });
    out.push_str("  \"router\": {\n");
    if let Some(address) = &plan.router {
        out.push_str(&format!(
            "    \"address\": \"{}\",\n    \"to\": \"{deployer}\",\n    \"data\": \"0x{}{}\",\n",
            checksum(address),
            "00".repeat(32),
            hex(router)
        ));
    }
    out.push_str(&format!("    \"bytecode\": \"0x{}\"\n  }}", hex(router)));
    if let Some((proxy, data)) = upgrade {
        out.push_str(&format!(
            ",\n  \"upgrade\": {{\n    \"to\": {},\n    \"data\": \"{data}\"\n  }}",
            json_string(proxy)
        ));
    }
    out.push_str("\n}\n");
    out
}

/// An address with its EIP-55 checksum.
fn checksum(address: &[u8; 20]) -> String {
    let lower = hex(address);
    let hash = keccak::keccak256(lower.as_bytes());
    let mut out = String::from("0x");
    for (i, ch) in lower.chars().enumerate() {
        let nibble = (hash[i / 2] >> if i % 2 == 0 { 4 } else { 0 }) & 0xf;
        if ch.is_ascii_alphabetic() && nibble >= 8 {
            out.push(ch.to_ascii_uppercase());
        } else {
            out.push(ch);
        }
    }
    out
}

/// The router and each facet: size against the limit, and the entrypoints each runs, by group.
pub fn facets(sources: &Sources, entry: &Path, opts: &Options) -> Result<String, Error> {
    let prog = modules::load(sources, entry)?;
    let name = artifact_contract_name(&prog, entry);
    let checked = check::check(prog, opts.evm)?;
    let built = split::build(&checked, &name, opts)?;
    let router = if built.facets.is_empty() {
        gen::entrypoints(&checked)?
    } else {
        built.entries.clone()
    };
    let limit = split::thousands(opts.size_limit);
    // What `deploy` appends after the code counts against EIP-170 only when it deploys.
    let appended = (checked.immutable_from..checked.transient_from)
        .any(|leaf| checked.dynamic_immutable(leaf as u32).is_some());
    let mut out = format!(
        "router  {} / {limit}{}\n",
        split::thousands(built.runtime.len()),
        if appended {
            "  static; deploy appends its dynamic immutables"
        } else {
            ""
        }
    );
    out.push_str(&group_lines(&router, &name));
    for facet in &built.facets {
        out.push_str(&format!(
            "\nfacet {}  {}  {} / {limit}\n",
            facet.name,
            checksum(&facet.address),
            split::thousands(facet.runtime.len())
        ));
        let forwarded = built.forwarded(facet);
        let names: Vec<&str> = forwarded.iter().map(|entry| entry.name.as_str()).collect();
        if !names.is_empty() {
            out.push_str(&format!("  {}\n", names.join(", ")));
        }
        let across: Vec<&str> = built
            .across
            .iter()
            .filter(|(module, _)| module == &facet.name)
            .map(|(_, func)| func.as_str())
            .collect();
        if !across.is_empty() {
            out.push_str(&format!("  called across: {}\n", across.join(", ")));
        }
        // The hooks the facet calls back into the contract for, which the router answers.
        let back: Vec<&str> = facet
            .hooks
            .iter()
            .filter(|hook| {
                built
                    .entries
                    .iter()
                    .any(|entry| entry.name.strip_suffix("#callback") == Some(hook.as_str()))
            })
            .map(|hook| modules::shown(hook))
            .collect();
        if !back.is_empty() {
            out.push_str(&format!("  calls back: {}\n", back.join(", ")));
        }
        let unused = facet.entries.len().saturating_sub(forwarded.len());
        if unused > 0 {
            out.push_str(&format!(
                "  ({unused} more external{} this contract does not declare)\n",
                if unused == 1 { "" } else { "s" }
            ));
        }
    }
    Ok(out)
}

/// The `use M exposing` block that exposes every external `module` declares, for a contract to
/// copy and trim, or, given `interfaces`, the line that exposes them. Either way, the hooks
/// those externals reach follow, for the contract to implement.
pub fn stubs(
    sources: &Sources,
    entry: &Path,
    module: &str,
    interfaces: &[String],
) -> Result<String, Error> {
    let prog = modules::load(sources, entry)?;
    let Some(decl) = prog.modules.iter().find(|decl| decl.name == module) else {
        return Err(error(0, 0, format!("unknown module `{module}`")));
    };
    let (out, notes) = if interfaces.is_empty() {
        exposing(decl).ok_or_else(|| {
            error(
                decl.line,
                decl.col,
                format!("module `{module}` declares no external functions"),
            )
        })?
    } else {
        for name in interfaces {
            if !prog.interfaces.iter().any(|iface| &iface.name == name) {
                return Err(error(0, 0, format!("unknown interface `{name}`")));
            }
        }
        (
            format!("use {module} exposing {}", interfaces.join(", ")),
            String::new(),
        )
    };
    let members: Vec<&str> = prog
        .interfaces
        .iter()
        .filter(|iface| interfaces.contains(&iface.name))
        .flat_map(|iface| iface.methods.iter().map(|m| m.name.as_str()))
        .collect();
    let mut hooks = hook_stubs(&prog, decl, |name| {
        interfaces.is_empty() || members.contains(&name)
    })?;
    let own = hooks.iter().position(|(m, _)| *m == decl.name);
    let mut block = notes;
    if let Some((_, lines)) = own.map(|i| hooks.remove(i)) {
        block.push_str(&format!("{STUBS_NOTE}{lines}"));
    }
    let mut out = if block.is_empty() && out.ends_with('}') {
        format!("{out}\n")
    } else if block.is_empty() {
        format!("{out};\n")
    } else {
        format!("{out} with {{\n{block}}}\n")
    };
    for (module, lines) in hooks {
        out.push_str(&format!(
            "\nuse {} with {{\n{STUBS_NOTE}{lines}}}\n",
            modules::shown(&module)
        ));
    }
    Ok(out)
}

const STUBS_NOTE: &str = "  (* The hooks these externals reach: the contract implements each, or skips one without a result. *)\n";

/// The hooks `decl`'s externals that `wanted` names reach, through any module, as the
/// contract writes them in each module's `use ... with`: `is skip;` for those without a
/// result, a commented stub for those with one.
fn hook_stubs(
    prog: &ast::Program,
    decl: &ast::ModuleDecl,
    wanted: impl Fn(&str) -> bool,
) -> Result<Vec<(String, String)>, Error> {
    let facet = split::facet_program(prog, &decl.name, &[]);
    if !facet
        .modules
        .iter()
        .any(|m| facet.compose.iter().any(|u| u.name == m.name) && !m.hooks.is_empty())
    {
        return Ok(Vec::new());
    }
    let checked = check::check_in(facet, false, evm_near(Path::new(&prog.origin)))?;
    let funcs = &checked.prog.funcs;
    let mut reached: Vec<usize> = Vec::new();
    let mut todo: Vec<usize> = (0..funcs.len())
        .filter(|&i| funcs[i].promoted.is_some() && wanted(&funcs[i].name))
        .collect();
    let mut seen = std::collections::HashSet::new();
    while let Some(i) = todo.pop() {
        if !seen.insert(i) {
            continue;
        }
        for &j in checked.calls.get(i).into_iter().flatten() {
            if funcs[j].hook_of.is_some() && !reached.contains(&j) {
                reached.push(j);
            }
            todo.push(j);
        }
    }
    reached.sort_by_key(|&j| (&funcs[j].origin, funcs[j].line, funcs[j].col));
    let mut out: Vec<(String, String)> = Vec::new();
    for j in reached {
        let Some(of) = &funcs[j].hook_of else {
            continue;
        };
        let Some(sig) = checked
            .prog
            .modules
            .iter()
            .find(|m| m.name == of.module.name)
            .and_then(|m| m.hooks.iter().find(|h| h.name == of.name))
        else {
            continue;
        };
        let line = if sig.ret.is_some() {
            format!("  (* {} *)\n", check::hook_stub(sig))
        } else {
            format!("  hook {} is skip;\n", of.name)
        };
        match out.iter_mut().find(|(m, _)| *m == of.module.name) {
            Some((_, lines)) => lines.push_str(&line),
            None => out.push((of.module.name.clone(), line)),
        }
    }
    Ok(out)
}

/// `use M exposing { ... }` with each of the module's external functions, and the reminders
/// for its `with` block of the guards they name, or `None` when it has none.
fn exposing(decl: &ast::ModuleDecl) -> Option<(String, String)> {
    let externals: Vec<&ast::Func> = decl
        .funcs
        .iter()
        .filter(|func| matches!(func.kind, ast::ItemKind::Entry | ast::ItemKind::View))
        .collect();
    if externals.is_empty() {
        return None;
    }
    let mut out = format!("use {} exposing {{\n", decl.name);
    for func in externals {
        let header = check::Header::of(func, &func.name);
        // A header too long for one line takes one parameter per line, and long error lists
        // wrap before a `|`, as the standard library writes them.
        let one_line = format!(
            "  {}({}){}",
            header.head,
            header.params.join("; "),
            header.ret
        );
        if one_line.len() <= 92 || header.params.is_empty() {
            out.push_str(&one_line);
        } else {
            out.push_str(&format!("  {}(\n", header.head));
            for (i, param) in header.params.iter().enumerate() {
                let end = if i + 1 < header.params.len() { ";" } else { "" };
                out.push_str(&format!("    {param}{end}\n"));
            }
            out.push_str(&format!("  ){}", header.ret));
        }
        if !header.raises.is_empty() {
            out.push('\n');
            let mut line = String::from("    raises");
            for (i, error) in header.raises.iter().enumerate() {
                let piece = if i == 0 {
                    format!(" {error}")
                } else {
                    format!(" | {error}")
                };
                if i > 0 && line.len() + piece.len() > 92 {
                    out.push_str(&line);
                    out.push('\n');
                    line = format!("     {piece}");
                } else {
                    line.push_str(&piece);
                }
            }
            out.push_str(&line);
        }
        out.push_str(";\n");
    }
    out.push('}');
    let mut notes = String::new();
    // Each guard the externals name is the contract's to write, and its errors join theirs.
    for guard in &decl.guards {
        let guarded: Vec<&str> = decl
            .funcs
            .iter()
            .filter(|func| func.guarded.as_ref().is_some_and(|g| g.name == guard.name))
            .map(|func| func.name.as_str())
            .collect();
        if guarded.is_empty() {
            continue;
        }
        let params: Vec<String> = guard
            .params
            .iter()
            .map(|p| format!("const {} : {}", p.name, check::shape_ty(&p.ty)))
            .collect();
        let params = if params.is_empty() {
            String::new()
        } else {
            format!("({})", params.join("; "))
        };
        notes.push_str(&format!(
            "  (* {} guards {}: write the check, and add its errors to {} `raises`.\n\n     guard {}{params} raises ... is {{ ... }} *)\n",
            decl.name,
            guarded.iter().map(|name| format!("`{name}`")).collect::<Vec<_>>().join(", "),
            if guarded.len() == 1 { "its" } else { "their" },
            guard.name
        ));
    }
    Some((out, notes))
}

/// `  Group: a, b` for each group, in the order they first appear.
fn group_lines(entries: &[gen::Entrypoint], contract: &str) -> String {
    let mut groups: Vec<(&gen::Group, Vec<&str>)> = Vec::new();
    for entry in entries
        .iter()
        .filter(|entry| !split::is_hidden(&entry.name))
    {
        match groups.iter_mut().find(|(group, _)| *group == &entry.group) {
            Some((_, names)) => names.push(&entry.name),
            None => groups.push((&entry.group, vec![&entry.name])),
        }
    }
    let mut out = String::new();
    for (group, names) in groups {
        out.push_str(&format!(
            "  {}: {}\n",
            split::label(group, contract),
            names.join(", ")
        ));
    }
    out
}

pub struct SourceError {
    pub path: String,
    pub error: Error,
}

impl fmt::Display for SourceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.error.file {
            Some(_) => write!(f, "{}", self.error),
            None => write!(f, "{}: {}", self.path, self.error),
        }
    }
}

#[derive(Default)]
pub struct DirOutput {
    pub wrote: Vec<PathBuf>,
    /// The stale ABI files `--clean` removed.
    pub removed: Vec<PathBuf>,
    pub failed: Vec<SourceError>,
    /// A note for each contract that was split.
    pub notes: Vec<String>,
}

/// The build options for each source file of a directory build.
pub type OptionsFor<'a> = &'a (dyn Fn(&Path) -> Result<Options, String> + Sync);

/// Compile every `.lithe` file under `dir`, outside hidden and symlinked directories, into
/// Foundry-style artifacts, skipping library files, which declare no contract.
/// `examples/bank.lithe` becomes `out/bank.lithe/bank.json`, and every facet a split contract
/// uses `facets/<Module>.json`, shared by the contracts that use it.
pub fn compile_dir(dir: &Path, out_dir: &Path, opts: OptionsFor) -> Result<DirOutput, Error> {
    emit_dir(dir, out_dir, None, opts)
}

/// What `lithe abi directory` writes, and where.
#[derive(Debug, Clone, Default)]
pub struct AbiDir {
    pub format: AbiFormat,
    /// Globs of source paths, relative to the directory, to leave out. `*` and `?` stay
    /// within a path segment, `**` crosses them, and a pattern that matches a directory
    /// leaves out everything under it.
    pub exclude: Vec<String>,
    /// Only contracts with entrypoints, no interfaces.
    pub contracts_only: bool,
    /// `out/<Name>.abi.json` rather than `out/<file>.lithe/<Name>.abi.json`.
    pub flat: bool,
    /// Remove ABI files of the format that this build didn't write.
    pub clean: bool,
}

/// Write a bare ABI file for every contract and interface declared under `dir`.
/// `examples/bank.lithe` becomes `out/bank.lithe/bank.abi.json`, and its interface `IBank`
/// `out/bank.lithe/IBank.abi.json`, or `.abi.ts` files in TypeScript. ABIs only need the
/// checked program, so nothing is built.
pub fn abi_dir(
    dir: &Path,
    out_dir: &Path,
    abi: &AbiDir,
    opts: OptionsFor,
) -> Result<DirOutput, Error> {
    let mut all = emit_dir(dir, out_dir, Some(abi), opts)?;
    if abi.clean {
        clean_abis(out_dir, abi.format, &mut all);
    }
    Ok(all)
}

/// `abi` is `None` for Foundry-style artifacts.
fn emit_dir(
    dir: &Path,
    out_dir: &Path,
    abi: Option<&AbiDir>,
    opts: OptionsFor,
) -> Result<DirOutput, Error> {
    let mut files = lithe_sources(dir)?;
    if let Some(abi) = abi {
        files.retain(|path| !excluded(&abi.exclude, path.strip_prefix(dir).unwrap_or(path)));
    }
    // Files compile independently, so they share the machine; the output keeps file order.
    let sources = Sources::disk_once();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let done = std::sync::Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get());
    std::thread::scope(|s| {
        for _ in 0..workers.min(files.len()) {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(s, || loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(path) = files.get(i) else { break };
                    let out = emit_file(&sources, path, out_dir, abi, opts);
                    done.lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .push((i, out));
                })
                .expect("spawn a compile thread");
        }
    });
    let mut done = done.into_inner().unwrap_or_else(|e| e.into_inner());
    done.sort_by_key(|(i, _)| *i);
    let mut all = DirOutput::default();
    let mut facets: Vec<(String, Facet)> = Vec::new();
    // A build claims its file's whole folder; an ABI build only the files it writes, so an
    // interfaces file may share a name with a contract file.
    let mut claimed: Vec<(String, &Path)> = Vec::new();
    for (i, (out, writes, used)) in done {
        let path = &files[i];
        let source = path.display().to_string();
        let folder = contract_dir(out_dir, path, abi);
        if !writes.is_empty() {
            let claims: Vec<&Path> = match abi {
                Some(_) => writes.iter().map(|(dest, _)| dest.as_path()).collect(),
                None => vec![folder.as_path()],
            };
            if let Some((clash, first)) = claims.iter().find_map(|&c| {
                claimed
                    .iter()
                    .find(|(seen, _)| *seen == folded(c))
                    .map(|(_, first)| (c, first))
            }) {
                all.failed.push(SourceError {
                    path: source,
                    error: error(
                        0,
                        0,
                        format!(
                            "{} also writes `{}`; rename one of the {}",
                            first.display(),
                            clash.display(),
                            if abi.is_some_and(|abi| abi.flat) {
                                "contracts or interfaces"
                            } else {
                                "files"
                            }
                        ),
                    ),
                });
                continue;
            }
            claimed.extend(claims.iter().map(|&c| (folded(c), path.as_path())));
            if let Err(err) = std::fs::create_dir_all(&folder) {
                all.failed.push(SourceError {
                    path: source,
                    error: error(0, 0, err.to_string()),
                });
                continue;
            }
        }
        for (dest, body) in writes {
            match write_if_changed(&dest, &body) {
                Ok(()) => all.wrote.push(dest),
                Err(err) => all.failed.push(SourceError {
                    path: source.clone(),
                    error: error(0, 0, err.to_string()),
                }),
            }
        }
        all.failed.extend(out.failed);
        all.notes.extend(out.notes);
        facets.extend(used);
    }
    if abi.is_none() {
        write_facets(out_dir, facets, &mut all);
    }
    Ok(all)
}

/// Writes `facets/<Module>.json` once for each facet the contracts use. When contracts build
/// one module into different facets, each is `facets/<Module>-<address prefix>.json`.
fn write_facets(out_dir: &Path, facets: Vec<(String, Facet)>, all: &mut DirOutput) {
    let dir = out_dir.join("facets");
    let mut unique: Vec<(String, Facet)> = Vec::new();
    for (source, facet) in facets {
        if !unique
            .iter()
            .any(|(_, seen)| seen.name == facet.name && seen.address == facet.address)
        {
            unique.push((source, facet));
        }
    }
    for (source, facet) in &unique {
        let shared = unique
            .iter()
            .filter(|(_, other)| other.name == facet.name)
            .count()
            > 1;
        let file = match shared {
            true => format!("{}-{}.json", facet.name, hex(&facet.address[..4])),
            false => format!("{}.json", facet.name),
        };
        let dest = dir.join(file);
        // A `<Module>.json` from a build with one facet of the module would read as current.
        let stale = dir.join(format!("{}.json", facet.name));
        let wrote = std::fs::create_dir_all(&dir)
            .and_then(|_| match shared.then(|| std::fs::remove_file(&stale)) {
                Some(Err(err)) if err.kind() != std::io::ErrorKind::NotFound => Err(err),
                _ => Ok(()),
            })
            .and_then(|_| write_if_changed(&dest, &facet_artifact(facet)));
        match wrote {
            Ok(()) => all.wrote.push(dest),
            Err(err) => all.failed.push(SourceError {
                path: source.clone(),
                error: error(0, 0, err.to_string()),
            }),
        }
    }
}

fn facet_artifact(facet: &Facet) -> String {
    let mut out = String::from("{\n  \"abi\": ");
    out.push_str(&reindent(facet.abi.to_json().trim_end()));
    out.push_str(",\n  \"bytecode\": ");
    write_bytecode(&mut out, &facet.bytecode, &[]);
    out.push_str(",\n  \"deployedBytecode\": ");
    write_bytecode(&mut out, &facet.deployed_bytecode, &[]);
    out.push_str(",\n  \"methodIdentifiers\": ");
    write_methods(&mut out, &facet.method_identifiers);
    out.push_str(&format!(
        ",\n  \"address\": \"{}\",\n  \"contractName\": ",
        checksum(&facet.address)
    ));
    out.push_str(&json_string(&facet.name));
    out.push_str("\n}\n");
    out
}

/// Builds one file of a directory build, returning the artifacts to write rather than writing
/// them, so a clash between files writes neither.
fn emit_file(
    sources: &Sources,
    path: &Path,
    out_dir: &Path,
    abi: Option<&AbiDir>,
    opts: OptionsFor,
) -> (DirOutput, Vec<(PathBuf, String)>, Vec<(String, Facet)>) {
    let mut out = DirOutput::default();
    let mut writes = Vec::new();
    let mut facets = Vec::new();
    let source = path.display().to_string();
    let failed = |error| SourceError {
        path: source.clone(),
        error,
    };
    let opts = match opts(path) {
        Ok(opts) => opts,
        Err(msg) => {
            out.failed.push(failed(error(0, 0, msg)));
            return (out, writes, facets);
        }
    };
    let folder = contract_dir(out_dir, path, abi);
    if let Some(abi) = abi {
        let abi_file = |name: &str, body: &Abi| {
            (
                folder.join(format!("{name}.{}", abi_ext(abi.format))),
                body.render(name, abi.format),
            )
        };
        let contracts = match contract_abis(sources, path, opts.evm) {
            Ok(contracts) => contracts,
            Err(errors) if is_library(sources, path, &errors) => Vec::new(),
            Err(errors) => {
                out.failed.extend(errors.into_iter().map(failed));
                return (out, writes, facets);
            }
        };
        if !abi.contracts_only {
            match interface_abis(sources, path) {
                Ok(abis) => writes.extend(abis.iter().map(|(name, body)| abi_file(name, body))),
                Err(err) => {
                    out.failed.push(failed(err));
                    return (out, writes, facets);
                }
            }
        }
        writes.extend(contracts.iter().map(|(name, body)| abi_file(name, body)));
    }
    let compiled = match abi {
        Some(_) => None,
        None => match compile(sources, path, &opts) {
            Ok(compiled) => Some(compiled),
            Err(errors) if is_library(sources, path, &errors) => None,
            Err(errors) => {
                out.failed.extend(errors.into_iter().map(failed));
                return (out, writes, facets);
            }
        },
    };
    for contract in compiled.into_iter().flat_map(|compiled| compiled.contracts) {
        writes.push((
            folder.join(format!("{}.json", contract.name)),
            foundry_artifact(&contract),
        ));
        out.notes.extend(
            contract
                .split
                .warnings
                .iter()
                .map(|w| w.trim_end().to_string()),
        );
        if let Some(note) = contract.note() {
            out.notes.push(format!("{source}: {note}"));
        }
        for facet in contract.plan.into_iter().flat_map(|plan| plan.facets) {
            facets.push((source.clone(), facet));
        }
    }
    if abi.is_some() {
        let clash = writes.iter().enumerate().find_map(|(i, (file, _))| {
            let key = folded(file);
            writes[..i]
                .iter()
                .any(|(seen, _)| folded(seen) == key)
                .then_some(file)
        });
        if let Some(file) = clash {
            out.failed.push(failed(error(
                1,
                1,
                format!(
                    "contracts or interfaces of this file share a name, ignoring case, so their ABIs would both be {}; rename one of them",
                    file.display()
                ),
            )));
            return (out, Vec::new(), facets);
        }
    }
    (out, writes, facets)
}

/// A path as case-insensitive file systems compare it.
fn folded(path: &Path) -> String {
    path.to_string_lossy().to_lowercase()
}

/// Whether `errors`, from compiling `path`, only say it has no entrypoints, and it declares
/// no contract: only modules, interfaces, internal functions, and shared declarations.
pub fn is_library(sources: &Sources, path: &Path, errors: &[Error]) -> bool {
    if !errors.iter().all(|err| err.message == route::NO_ENTRIES) {
        return false;
    }
    sources
        .canonicalize(path)
        .and_then(|path| sources.read(&path))
        .is_ok_and(|text| declares_no_contract(&text))
}

pub(crate) fn declares_no_contract(text: &str) -> bool {
    let Ok(prog) = parse::parse(text) else {
        return false;
    };
    prog.contract_name.is_none()
        && prog.funcs.iter().all(|func| {
            matches!(
                func.kind,
                ast::ItemKind::Function | ast::ItemKind::Readonly | ast::ItemKind::Pure
            )
        })
        && prog.domains.is_empty()
        && prog.compose.is_empty()
        && prog.facets.is_empty()
        && prog.exposes.is_empty()
        && prog.supports.is_empty()
        && prog.hooks.is_empty()
        && prog.guards.is_empty()
        && prog.guard.is_none()
        && !prog.upgradeable
        && !prog.types.iter().any(|decl| decl.name == "storage")
}

fn contract_dir(out_dir: &Path, source: &Path, abi: Option<&AbiDir>) -> PathBuf {
    match abi {
        Some(abi) if abi.flat => out_dir.to_path_buf(),
        _ => out_dir.join(source.file_name().unwrap_or_default()),
    }
}

/// The ABI of each contract `entry` defines, by name, from the checked program alone.
fn contract_abis(
    sources: &Sources,
    entry: &Path,
    evm: EvmVersion,
) -> Result<Vec<(String, Abi)>, Vec<Error>> {
    let prog = modules::load(sources, entry)?;
    let mut abis = Vec::new();
    let mut errors = Vec::new();
    for unit in modules::split_units(prog) {
        let name = artifact_contract_name(&unit, entry);
        let origin = unit.origin.clone();
        match check::check(unit, evm).and_then(|checked| route::abi(&checked)) {
            Ok(abi) => abis.push((name, abi)),
            Err(err) => errors.push(err.in_file(&origin)),
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(abis)
}

fn abi_ext(format: AbiFormat) -> &'static str {
    match format {
        AbiFormat::Json => "abi.json",
        AbiFormat::Ts => "abi.ts",
    }
}

/// Whether a glob of `patterns` matches `path` or a directory it is in.
fn excluded(patterns: &[String], path: &Path) -> bool {
    fn glob(p: &[u8], s: &[u8]) -> bool {
        match p {
            [] => s.is_empty(),
            [b'*', b'*', rest @ ..] => {
                let rest = rest.strip_prefix(b"/").unwrap_or(rest);
                rest.is_empty()
                    || (0..=s.len()).any(|i| (i == 0 || s[i - 1] == b'/') && glob(rest, &s[i..]))
            }
            [b'*', rest @ ..] => (0..=s.len())
                .take_while(|&i| i == 0 || s[i - 1] != b'/')
                .any(|i| glob(rest, &s[i..])),
            [b'?', rest @ ..] => s.first().is_some_and(|&c| c != b'/') && glob(rest, &s[1..]),
            [c, rest @ ..] => s.first() == Some(c) && glob(rest, &s[1..]),
        }
    }
    path.ancestors()
        .filter(|dir| !dir.as_os_str().is_empty())
        .any(|dir| {
            let dir = dir.to_string_lossy().replace('\\', "/");
            patterns.iter().any(|pattern| {
                let pattern = pattern.strip_prefix("./").unwrap_or(pattern);
                glob(pattern.trim_end_matches('/').as_bytes(), dir.as_bytes())
            })
        })
}

/// Writes `body` to `dest` unless it already holds it, through a file renamed over it, so a
/// reader sees the old file or the new one, never part of one.
fn write_if_changed(dest: &Path, body: &str) -> std::io::Result<()> {
    if std::fs::read(dest).is_ok_and(|have| have == body.as_bytes()) {
        return Ok(());
    }
    let name = dest.file_name().unwrap_or_default().to_string_lossy();
    let temp = dest.with_file_name(format!(".{name}.{}.tmp", std::process::id()));
    std::fs::write(&temp, body)
        .and_then(|()| std::fs::rename(&temp, dest))
        .inspect_err(|_| {
            let _ = std::fs::remove_file(&temp);
        })
}

/// Removes each `format` ABI file under `out_dir` that `all` didn't write, and folders that
/// leaves empty. A build with a failed file keeps them all, as its ABIs may come back.
fn clean_abis(out_dir: &Path, format: AbiFormat, all: &mut DirOutput) {
    if !all.failed.is_empty() {
        all.notes
            .push("--clean removed nothing, as some files failed".to_string());
        return;
    }
    let suffix = format!(".{}", abi_ext(format));
    let mut dirs = vec![out_dir.to_path_buf()];
    let mut walked = Vec::new();
    while let Some(dir) = dirs.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            match entry.file_type() {
                Ok(kind) if kind.is_dir() => dirs.push(path),
                Ok(kind)
                    if kind.is_file()
                        && path.to_string_lossy().ends_with(&suffix)
                        && !all.wrote.contains(&path) =>
                {
                    match std::fs::remove_file(&path) {
                        Ok(()) => all.removed.push(path),
                        Err(err) => all.failed.push(SourceError {
                            path: path.display().to_string(),
                            error: error(0, 0, err.to_string()),
                        }),
                    }
                }
                _ => {}
            }
        }
        walked.push(dir);
    }
    for dir in walked.iter().skip(1).rev() {
        if all.removed.iter().any(|path| path.starts_with(dir)) {
            let _ = std::fs::remove_dir(dir);
        }
    }
}

pub(crate) fn artifact_contract_name(prog: &ast::Program, source: &Path) -> String {
    if let Some(name) = &prog.contract_name {
        return name.clone();
    }
    let stem = source
        .file_stem()
        .and_then(|stem| stem.to_str())
        .unwrap_or("contract");
    let mut chars = stem.chars();
    match chars.next() {
        Some(first) => first.to_uppercase().collect::<String>() + chars.as_str(),
        None => "Contract".to_string(),
    }
}

fn foundry_artifact(contract: &Contract) -> String {
    let mut out = String::from("{\n  \"abi\": ");
    out.push_str(&reindent(contract.abi.to_json().trim_end()));
    out.push_str(",\n  \"bytecode\": ");
    write_bytecode(&mut out, &contract.bytecode, &[]);
    out.push_str(",\n  \"deployedBytecode\": ");
    write_bytecode(
        &mut out,
        &contract.deployed_bytecode,
        &contract.immutable_references,
    );
    out.push_str(",\n  \"methodIdentifiers\": ");
    write_methods(&mut out, &contract.method_identifiers);
    if !contract.split.facets.is_empty() {
        out.push_str(",\n  \"facets\": [");
        for (i, part) in contract.split.facets.iter().enumerate() {
            out.push_str(if i == 0 { "\n" } else { ",\n" });
            let sels: Vec<String> = contract
                .split
                .forwarded(part)
                .iter()
                .map(|entry| format!("\"{}\"", hex(&entry.sel)))
                .collect();
            out.push_str(&format!(
                "    {{\n      \"name\": {},\n      \"address\": \"{}\",\n      \"selectors\": [{}]\n    }}",
                json_string(&part.name),
                checksum(&part.address),
                sels.join(", ")
            ));
        }
        out.push_str("\n  ]");
    }
    if let Some(plan) = contract.plan_json() {
        out.push_str(",\n  \"plan\": ");
        out.push_str(&reindent(plan.trim_end()));
    }
    out.push_str(",\n  \"contractName\": ");
    out.push_str(&json_string(&contract.name));
    out.push_str("\n}\n");
    out
}

fn reindent(text: &str) -> String {
    let mut lines = text.lines();
    let Some(first) = lines.next() else {
        return "[]".to_string();
    };
    let mut out = first.to_string();
    for line in lines {
        out.push_str("\n  ");
        out.push_str(line);
    }
    out
}

fn write_bytecode(out: &mut String, code: &[u8], immutables: &[(String, Vec<(usize, usize)>)]) {
    out.push_str("{\n    \"object\": \"0x");
    out.push_str(&hex(code));
    out.push_str("\",\n    \"sourceMap\": \"\",\n    \"linkReferences\": {}");
    if !immutables.is_empty() {
        out.push_str(",\n    \"immutableReferences\": {");
        for (i, (id, sites)) in immutables.iter().enumerate() {
            let sites: Vec<String> = sites
                .iter()
                .map(|(start, length)| format!("{{ \"start\": {start}, \"length\": {length} }}"))
                .collect();
            out.push_str(if i == 0 { "\n      " } else { ",\n      " });
            out.push_str(&format!("{}: [{}]", json_string(id), sites.join(", ")));
        }
        out.push_str("\n    }");
    }
    out.push_str("\n  }");
}

fn write_methods(out: &mut String, methods: &[(String, [u8; 4])]) {
    if methods.is_empty() {
        out.push_str("{}");
        return;
    }
    out.push_str("{\n");
    for (i, (sig, sel)) in methods.iter().enumerate() {
        out.push_str("    ");
        out.push_str(&json_string(sig));
        out.push_str(": \"");
        for byte in sel {
            out.push_str(&format!("{byte:02x}"));
        }
        out.push('"');
        if i + 1 != methods.len() {
            out.push(',');
        }
        out.push('\n');
    }
    out.push_str("  }");
}

fn json_string(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            ch => out.push(ch),
        }
    }
    out.push('"');
    out
}

/// `x.spec.lithe` holds the spec blocks of `x.lithe`, and is no program of its own.
pub(crate) fn is_spec_file(path: &Path) -> bool {
    path.file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name.ends_with(".spec.lithe"))
}

fn lithe_sources(dir: &Path) -> Result<Vec<PathBuf>, Error> {
    let mut files = Vec::new();
    lithe_files(dir, &mut files).map_err(|err| error(0, 0, format!("{}: {err}", dir.display())))?;
    files.retain(|path| !is_spec_file(path));
    files.sort();
    if files.is_empty() {
        return Err(error(0, 0, format!("no .lithe files in {}", dir.display())));
    }
    Ok(files)
}

fn hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        out.push(HEX[(byte >> 4) as usize] as char);
        out.push(HEX[(byte & 0xf) as usize] as char);
    }
    out
}

pub fn storage_layout(sources: &Sources, entry: &Path) -> Result<String, Error> {
    let checked = checked(sources, entry)?;
    Ok(format_layout(&checked.layout) + &format_transient(&checked.transient_layout))
}

pub fn storage_diff(sources: &Sources, before: &Path, after: &Path) -> Result<String, Error> {
    let old = checked(sources, before)?;
    let new = checked(sources, after)?;
    Ok(format_diff(&old.layout, &new.layout))
}

/// The storage comparison, and when either version is split, which facets the upgrade
/// deploys: a facet whose address the old version already uses is reused.
pub fn upgrade_check(
    sources: &Sources,
    before: &Path,
    after: &Path,
    opts: &Options,
) -> Result<String, Vec<Error>> {
    let diff = storage_diff(sources, before, after)?;
    let old = compile(sources, before, opts)?.single()?;
    let new = compile(sources, after, opts)?.single()?;
    let parts = |split: &split::Split| -> Vec<split::Facet> { split.facets.clone() };
    if parts(&old.split).is_empty() && parts(&new.split).is_empty() {
        return Ok(diff);
    }
    let had: std::collections::HashSet<[u8; 20]> =
        parts(&old.split).iter().map(|part| part.address).collect();
    let mut rows = vec![(
        "router".to_string(),
        if old.deployed_bytecode == new.deployed_bytecode {
            "unchanged"
        } else {
            "changed"
        },
        String::new(),
    )];
    for part in &parts(&new.split) {
        rows.push((
            part.name.clone(),
            if had.contains(&part.address) {
                "unchanged"
            } else {
                "new"
            },
            checksum(&part.address),
        ));
    }
    let width = rows
        .iter()
        .map(|(label, _, _)| label.len())
        .max()
        .unwrap_or(0);
    let mut section = String::from("facets\n");
    for (label, status, address) in rows {
        let line = format!("  {label:width$}  {status:9}  {address}");
        section.push_str(line.trim_end());
        section.push('\n');
    }
    section.push('\n');
    // The verdict stays last.
    let body = diff.trim_end_matches('\n');
    let (head, verdict) = body.rsplit_once('\n').unwrap_or(("", body));
    let head = if head.is_empty() {
        String::new()
    } else {
        format!("{head}\n")
    };
    Ok(format!("{head}{section}{verdict}\n"))
}

/// What `lithe upgrade` prints: the proxy's `upgradeToAndCall`. For a split contract, the
/// deployment plan with it, and the new router's `CREATE2` address when `implementation` is
/// not given.
pub fn upgrade_plan(
    sources: &Sources,
    entry: &Path,
    proxy: &str,
    migrate: &str,
    implementation: Option<&str>,
    args: &[String],
    opts: &Options,
) -> Result<String, Vec<Error>> {
    let contract = compile(sources, entry, opts)?.single()?;
    let Some(plan) = &contract.plan else {
        let Some(implementation) = implementation else {
            return Err(error(0, 0, "upgrade requires --impl <address>").into());
        };
        let data = upgrade_calldata(sources, entry, migrate, implementation, args)?;
        return Ok(format!("to: {proxy}\ndata: {data}\n"));
    };
    let router = checksum(&split::create2(&opts.deployer, &contract.bytecode));
    let data = upgrade_calldata(
        sources,
        entry,
        migrate,
        implementation.unwrap_or(&router),
        args,
    )?;
    Ok(plan_json(plan, &contract.bytecode, Some((proxy, &data))))
}

pub fn upgrade_calldata(
    sources: &Sources,
    entry: &Path,
    migrate: &str,
    implementation: &str,
    args: &[String],
) -> Result<String, Error> {
    let checked = checked(sources, entry)?;
    if !checked.prog.upgradeable {
        return Err(error(1, 1, "contract is not upgradeable"));
    }
    let Some(func) = checked
        .prog
        .funcs
        .iter()
        .find(|func| func.kind == ast::ItemKind::Migrate && func.name == migrate)
    else {
        return Err(error(1, 1, format!("unknown migration `{migrate}`")));
    };
    if args.len() != func.params.len() {
        return Err(error(
            func.line,
            func.col,
            format!("`{migrate}` expects {} arguments", func.params.len()),
        ));
    }
    let parts: Vec<String> = migration_params(&checked, func)?
        .into_iter()
        .map(|(_, ty)| ty)
        .collect();
    let words = args
        .iter()
        .map(|arg| parse_word(arg))
        .collect::<Result<Vec<_>, _>>()?;
    let inner_sig = format!("{migrate}({})", parts.join(","));
    let mut inner = keccak::selector(&inner_sig).to_vec();
    for word in words {
        inner.extend_from_slice(&word.to_be_bytes());
    }
    let mut data = keccak::selector("upgradeToAndCall(address,bytes)").to_vec();
    data.extend_from_slice(&parse_word(implementation)?.to_be_bytes());
    let mut offset = [0u8; 32];
    offset[31] = 64;
    data.extend_from_slice(&offset);
    let mut len = [0u8; 32];
    let size = inner.len() as u64;
    len[24..].copy_from_slice(&size.to_be_bytes());
    data.extend_from_slice(&len);
    data.extend_from_slice(&inner);
    let pad = (32 - inner.len() % 32) % 32;
    data.extend(std::iter::repeat_n(0, pad));
    Ok(format!("0x{}", hex(&data)))
}

/// A migration's parameters, by name and ABI type: each must be a single word.
fn migration_params(
    checked: &check::Checked,
    func: &ast::Func,
) -> Result<Vec<(String, String)>, Error> {
    let mut out = Vec::new();
    for param in &func.params {
        let fields = check::abi_fields(&checked.types, param.ty_id, &param.name)?;
        if fields.len() != 1 {
            return Err(error(
                param.line,
                param.col,
                "migration arguments must be a single word",
            ));
        }
        out.push((param.name.clone(), fields[0].ty.clone()));
    }
    Ok(out)
}

fn migrations(checked: &check::Checked) -> Result<Vec<(String, Vec<(String, String)>)>, Error> {
    checked
        .prog
        .funcs
        .iter()
        .filter(|func| func.kind == ast::ItemKind::Migrate)
        .map(|func| Ok((func.name.clone(), migration_params(checked, func)?)))
        .collect()
}

fn storage_words(layout: &[check::DomainLayout]) -> Vec<StorageWord> {
    let mut out = Vec::new();
    for domain in layout {
        for ((name, ty), words) in domain.fields.iter().zip(&domain.words) {
            for &(slot, offset, bytes) in words {
                out.push(StorageWord {
                    field: format!("{}.{name}", domain.name),
                    ty: ty.clone(),
                    slot: slot.to_be_bytes(),
                    offset,
                    bytes,
                });
            }
        }
    }
    out
}

pub(crate) fn format_layout(layout: &[check::DomainLayout]) -> String {
    let mut out = String::new();
    for domain in layout {
        out.push_str(&domain.name);
        if domain.id.is_empty() {
            out.push('\n');
        } else {
            out.push_str(&format!(" \"{}\"\n", domain.id));
        }
        out.push_str(&format!("  root: {}\n", word_hex(domain.root)));
        let width = domain
            .fields
            .iter()
            .map(|(name, ty)| name.len() + ty.len() + 2)
            .max()
            .unwrap_or(0);
        for ((name, ty), place) in domain.fields.iter().zip(&domain.places) {
            let field = format!("{name}: {ty}");
            out.push_str(&format!("  {field:width$}  {place}\n"));
        }
        out.push('\n');
    }
    if out.is_empty() {
        out.push_str("no storage domains\n");
    }
    out
}

/// Transient storage is listed apart: it has no root, lives for one transaction, and is
/// never part of the upgradeable layout.
pub(crate) fn format_transient(layout: &[check::DomainLayout]) -> String {
    let mut out = String::new();
    for domain in layout {
        out.push_str(&domain.name);
        out.push('\n');
        let width = domain
            .fields
            .iter()
            .map(|(name, ty)| name.len() + ty.len() + 2)
            .max()
            .unwrap_or(0);
        for ((name, ty), place) in domain.fields.iter().zip(&domain.places) {
            let field = format!("{name}: {ty}");
            out.push_str(&format!("  {field:width$}  transient {place}\n"));
        }
        out.push('\n');
    }
    out
}

fn format_diff(before: &[check::DomainLayout], after: &[check::DomainLayout]) -> String {
    let mut out = String::new();
    let mut compatible = true;
    for domain in after {
        let old = before
            .iter()
            .find(|item| item.id == domain.id && item.name == domain.name);
        out.push_str(&domain.name);
        out.push('\n');
        let Some(old) = old else {
            out.push_str("  added\n\n");
            continue;
        };
        let shared = old.fields.len().min(domain.fields.len());
        for index in 0..shared {
            let (old_name, old_ty) = &old.fields[index];
            let (new_name, new_ty) = &domain.fields[index];
            if old_name == new_name && same_storage(old_ty, new_ty) {
                out.push_str(&format!("  {new_name} unchanged\n"));
            } else {
                compatible = false;
                out.push_str(&format!("  {old_name} changed -> {new_name}\n"));
            }
        }
        for (name, _) in old.fields.iter().skip(shared) {
            compatible = false;
            out.push_str(&format!("  {name} removed\n"));
        }
        for (name, _) in domain.fields.iter().skip(shared) {
            out.push_str(&format!("  {name} added\n"));
        }
        out.push('\n');
    }
    for domain in before {
        if after
            .iter()
            .any(|item| item.id == domain.id && item.name == domain.name)
        {
            continue;
        }
        compatible = false;
        out.push_str(&domain.name);
        out.push_str(" removed\n\n");
    }
    out.push_str(if compatible {
        "compatible\n"
    } else {
        "incompatible\n"
    });
    out
}

/// Whether a field of storage shape `old` reads the same as `new`: the same shape, or one where
/// a variant with no payloads gains cases after its last. Such a variant is its case's index as a
/// `uint8`, so the old cases keep their values and slots, as a map key or anywhere else.
fn same_storage(old: &str, new: &str) -> bool {
    const OPEN: &str = "variant(";
    let (mut a, mut b) = (old, new);
    loop {
        match (a.find(OPEN), b.find(OPEN)) {
            (Some(i), Some(j)) if a[..i] == b[..j] => {
                let (a_rest, b_rest) = (&a[i + OPEN.len()..], &b[j + OPEN.len()..]);
                let (Some(x), Some(y)) = (closing(a_rest), closing(b_rest)) else {
                    return false;
                };
                let (old_cases, new_cases) = (&a_rest[..x], &b_rest[..y]);
                let appended = !old_cases.contains(" of ")
                    && !new_cases.contains(" of ")
                    && new_cases
                        .split(" | ")
                        .collect::<Vec<_>>()
                        .starts_with(&old_cases.split(" | ").collect::<Vec<_>>());
                if old_cases != new_cases && !appended {
                    return false;
                }
                a = &a_rest[x + 1..];
                b = &b_rest[y + 1..];
            }
            (None, None) => return a == b,
            _ => return false,
        }
    }
}

/// Where the `)` that closes an already open `(` is in `text`.
fn closing(text: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (i, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' if depth == 0 => return Some(i),
            ')' => depth -= 1,
            _ => {}
        }
    }
    None
}

fn parse_word(text: &str) -> Result<word::Word, Error> {
    let word = if let Some(hex) = text.strip_prefix("0x") {
        word::Word::from_hex(hex)
    } else {
        word::Word::from_dec(text)
    };
    word.ok_or_else(|| error(0, 0, format!("cannot encode `{text}`")))
}

fn word_hex(word: word::Word) -> String {
    format!("0x{}", hex(&word.to_be_bytes()))
}

/// The option nearest `name` by edit distance, when one is near enough to be a misspelling.
/// Each edit is an insertion, a deletion, a substitution, or a swap of neighbours; case is
/// free.
pub(crate) fn closest<'a>(
    name: &str,
    options: impl IntoIterator<Item = &'a str>,
) -> Option<&'a str> {
    let distance = |a: &str, b: &str| {
        let a: Vec<char> = a.chars().map(|c| c.to_ascii_lowercase()).collect();
        let b: Vec<char> = b.chars().map(|c| c.to_ascii_lowercase()).collect();
        let mut d = vec![vec![0usize; b.len() + 1]; a.len() + 1];
        for (i, row) in d.iter_mut().enumerate() {
            row[0] = i;
        }
        for j in 0..=b.len() {
            d[0][j] = j;
        }
        for i in 1..=a.len() {
            for j in 1..=b.len() {
                let cost = usize::from(a[i - 1] != b[j - 1]);
                d[i][j] = (d[i - 1][j] + 1)
                    .min(d[i][j - 1] + 1)
                    .min(d[i - 1][j - 1] + cost);
                if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                    d[i][j] = d[i][j].min(d[i - 2][j - 2] + 1);
                }
            }
        }
        d[a.len()][b.len()]
    };
    let limit = (name.chars().count() / 3).max(1);
    options
        .into_iter()
        .filter(|option| *option != name)
        .map(|option| (distance(name, option), option))
        .filter(|(d, _)| *d <= limit)
        .min_by_key(|(d, _)| *d)
        .map(|(_, option)| option)
}

pub(crate) fn error(line: u32, column: u32, message: impl Into<String>) -> Error {
    Error {
        file: None,
        line,
        column,
        message: message.into(),
        more: Vec::new(),
    }
}

#[cfg(test)]
mod evm;

#[cfg(test)]
mod session_cache {
    use std::path::Path;

    use super::*;

    #[test]
    fn second_analysis_does_not_recheck() {
        let cache = ModuleCache::new();
        let path = Path::new("bench/counter.lithe");
        let text = std::fs::read_to_string(path).expect("counter");
        assert!(cache.analyze_frontend(path, &text).error.is_none());
        let n = cache.check_count();
        assert!(n > 0);
        assert!(cache.analyze_frontend(path, &text).error.is_none());
        assert_eq!(cache.check_count(), n);
    }

    #[test]
    fn undo_reuses_the_checked_program() {
        let cache = ModuleCache::new();
        let path = Path::new("bench/counter.lithe");
        let text = std::fs::read_to_string(path).expect("counter");
        let edited = format!("{text}\n");
        assert!(cache.analyze_frontend(path, &text).error.is_none());
        assert!(cache.analyze_frontend(path, &edited).error.is_none());
        let n = cache.check_count();
        assert!(cache.analyze_frontend(path, &text).error.is_none());
        assert_eq!(cache.check_count(), n);
        assert!(cache.analyze_frontend(path, &edited).error.is_none());
        assert_eq!(cache.check_count(), n);
    }
}
