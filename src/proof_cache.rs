//! `lithe prove`'s results on disk: proving what this build of lithe has proved before answers
//! at once.

use std::io;
use std::path::Path;

use crate::keccak::keccak256;
use crate::{config, modules, split, EvmVersion, Proof, ProveOptions, Sources};

/// [`crate::prove`], answered from the cache in `dir` when this build of lithe proved the same
/// inputs before; the flag says it was. Only results with every claim proved are kept: an unknown
/// depends on the machine and the moment, and a FAILED claim is being edited anyway. With
/// `LITHE_PROVE_LOG` or `LITHE_PROVE_DEBUG` set it always proves, since the trace is the point.
pub fn prove_cached(
    sources: &Sources,
    entry: &Path,
    opts: &ProveOptions,
    dir: Option<&Path>,
) -> Result<(Proof, bool), crate::Error> {
    let debugging = ["LITHE_PROVE_LOG", "LITHE_PROVE_DEBUG"]
        .iter()
        .any(|var| std::env::var_os(var).is_some());
    let Some(dir) = dir.filter(|_| !debugging) else {
        return Ok((crate::prove(sources, entry, opts)?, false));
    };
    let key = proof_key(sources, entry, opts);
    let path = key.as_deref().map(|key| split::entry_in(dir, key));
    if let Some(proof) = path
        .as_deref()
        .and_then(|path| std::fs::read(path).ok())
        .and_then(|bytes| decode(&bytes))
    {
        return Ok((proof, true));
    }
    let proof = crate::prove(sources, entry, opts)?;
    // A file edited while the prover ran changes the key: the result is of neither version.
    if let Some(path) = path.filter(|_| {
        proof.failed == 0 && proof.unknown == 0 && key == proof_key(sources, entry, opts)
    }) {
        split::store(&path, &encode(&proof));
    }
    Ok((proof, false))
}

/// What a verdict depends on besides the build of lithe, which [`split::entry_in`] adds: each
/// file the loader reads, by path and content, and the spec file beside each, or that there is
/// none; the `lithe.toml` and `lithe.lock` the build reads; the build options as resolved;
/// `--timeout`, `--source` and `--code`. `--jobs` is left out: a question's budget is solver CPU
/// time however many run at once, and only fully proved results are kept. `None` when a file
/// can't be read, so nothing is cached.
fn proof_key(sources: &Sources, entry: &Path, opts: &ProveOptions) -> Option<String> {
    let mut touched = Vec::new();
    modules::load_in(
        sources,
        entry,
        None,
        None,
        EvmVersion::default(),
        &mut touched,
    )
    .ok()?;
    let build = match &opts.build {
        Some(build) => build.clone(),
        None => crate::build_options(entry).ok()?,
    };
    let mut out = Vec::new();
    let mut put = |bytes: Option<&[u8]>| match bytes {
        Some(bytes) => {
            out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
            out.extend_from_slice(bytes);
        }
        None => out.extend_from_slice(&u64::MAX.to_le_bytes()),
    };
    put(Some(b"prove"));
    let options = format!("{} {} {build:?}", opts.timeout, opts.source);
    put(Some(options.as_bytes()));
    put(opts.code.as_deref());
    let read = |path: &Path| match modules::std_source(path) {
        Some(src) => Ok(Some(src.to_string())),
        None => match sources.read(path) {
            Ok(src) => Ok(Some(src)),
            Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(err) => Err(err),
        },
    };
    let root = config::find(entry).ok()?.root;
    let project = ["lithe.toml", "lithe.lock"].map(|name| root.as_ref().map(|r| r.join(name)));
    let files = std::iter::once(entry.to_path_buf())
        .chain(touched.into_iter().map(|(path, _)| path))
        .flat_map(|path| [modules::spec_path(&path), Some(path)])
        .chain(project)
        .flatten();
    for path in files {
        put(Some(path.as_os_str().as_encoded_bytes()));
        put(read(&path).ok()?.as_deref().map(str::as_bytes));
    }
    Some(crate::hex(&keccak256(&out)))
}

/// A proved result: a hash of the rest, so a damaged entry reads as none, the claims proved, and
/// the text.
fn encode(proof: &Proof) -> Vec<u8> {
    let mut body = (proof.proved as u64).to_le_bytes().to_vec();
    body.extend_from_slice(proof.text.as_bytes());
    let mut out = keccak256(&body).to_vec();
    out.extend_from_slice(&body);
    out
}

fn decode(bytes: &[u8]) -> Option<Proof> {
    let (sum, body) = bytes.split_at_checked(32)?;
    if keccak256(body) != sum {
        return None;
    }
    let (proved, text) = body.split_at_checked(8)?;
    Some(Proof {
        text: String::from_utf8(text.to_vec()).ok()?,
        proved: u64::from_le_bytes(proved.try_into().ok()?) as usize,
        failed: 0,
        unknown: 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    const LIB: &str = "pure function pick(const n : uint) : uint is n\n";
    const MAIN: &str = "import \"./lib/pick\";\nstorage is record { count : uint; }\n\
                        external function set(const n : uint) is { storage.count := pick(n); }\n";
    const SPEC: &str = "spec for set is {\n  ensures new.storage.count = n;\n}\n";

    fn temp_dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("lithe-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        dir
    }

    fn run(files: [&str; 3], opts: &ProveOptions, dir: Option<&Path>) -> (Proof, bool) {
        let [lib, main, spec] = files;
        let sources = Sources::memory([
            ("lib/pick.lithe", lib),
            ("contract.lithe", main),
            ("contract.spec.lithe", spec),
        ]);
        prove_cached(&sources, Path::new("contract.lithe"), opts, dir)
            .unwrap_or_else(|err| panic!("{err}"))
    }

    fn source() -> ProveOptions {
        ProveOptions {
            source: true,
            ..ProveOptions::default()
        }
    }

    fn entries(dir: &Path) -> Vec<PathBuf> {
        std::fs::read_dir(dir)
            .map(|dir| dir.map(|e| e.unwrap().path()).collect())
            .unwrap_or_default()
    }

    #[test]
    fn a_proof_is_read_back_until_an_input_changes() {
        let dir = temp_dir("proof-cache-hits");
        let dir = Some(dir.as_path());
        let files = [LIB, MAIN, SPEC];
        let (first, hit) = run(files, &source(), dir);
        assert!(!hit && first.proved > 0 && first.failed == 0 && first.unknown == 0);
        let (second, hit) = run(files, &source(), dir);
        assert!(hit);
        assert_eq!(
            (second.text, second.proved, second.failed, second.unknown),
            (first.text, first.proved, 0, 0)
        );
        let jobs = ProveOptions {
            jobs: 3,
            ..source()
        };
        assert!(run(files, &jobs, dir).1, "--jobs changes no verdict");

        let edit = |file: &str| format!("{file}(* edited *)\n");
        let (lib, main, spec) = (edit(LIB), edit(MAIN), edit(SPEC));
        for changed in [[&*lib, MAIN, SPEC], [LIB, &main, SPEC], [LIB, MAIN, &spec]] {
            assert!(!run(changed, &source(), dir).1, "{changed:?}");
        }
        let timeout = ProveOptions {
            timeout: 7,
            ..source()
        };
        assert!(!run(files, &timeout, dir).1, "--timeout");
        let bytecode = ProveOptions::default();
        assert!(!run(files, &bytecode, dir).1, "--source off");
        assert!(run(files, &bytecode, dir).1);
    }

    #[test]
    fn only_full_proofs_are_kept() {
        let dir = temp_dir("proof-cache-failed");
        let wrong = SPEC.replace("= n;", "= n + 1;");
        let (proof, _) = run([LIB, MAIN, &wrong], &source(), Some(&dir));
        assert!(proof.failed > 0, "{}", proof.text);
        assert!(entries(&dir).is_empty());
    }

    #[test]
    fn a_damaged_entry_is_a_miss() {
        let dir = temp_dir("proof-cache-damaged");
        let files = [LIB, MAIN, SPEC];
        let (first, _) = run(files, &source(), Some(&dir));
        let [entry] = entries(&dir).try_into().unwrap();
        let bytes = std::fs::read(&entry).unwrap();
        let mut flipped = bytes.clone();
        *flipped.last_mut().unwrap() ^= 1;
        for damaged in [&bytes[..bytes.len() - 1], &bytes[..10], &flipped[..], b""] {
            std::fs::write(&entry, damaged).unwrap();
            let (proof, hit) = run(files, &source(), Some(&dir));
            assert!(!hit);
            assert_eq!(proof.text, first.text);
        }
    }

    #[test]
    fn no_directory_reads_and_writes_nothing() {
        let dir = temp_dir("proof-cache-off");
        let files = [LIB, MAIN, SPEC];
        run(files, &source(), Some(&dir));
        let before = entries(&dir);
        assert!(!run(files, &source(), None).1);
        assert_eq!(entries(&dir), before);
    }
}
