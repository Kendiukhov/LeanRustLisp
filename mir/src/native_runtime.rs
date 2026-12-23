// Both Rust emitters include these helpers verbatim. Convert LRL Text at the
// call sites so failures have the same behavior for either representation.
fn runtime_fail(message: &str) -> ! {
    eprintln!("{}", message);
    std::process::exit(1)
}

fn runtime_read_utf8(path: &str) -> String {
    std::fs::read_to_string(path)
        .unwrap_or_else(|err| runtime_fail(&format!("read_file failed for '{}': {}", path, err)))
}

fn runtime_write_utf8(path: &str, contents: &str) {
    std::fs::write(path, contents)
        .unwrap_or_else(|err| runtime_fail(&format!("write_file failed for '{}': {}", path, err)));
}

// The immutable runtime cannot enforce interior mutability. Stop at the
// inserted check before executing any operation that relies on it.
fn runtime_refcell_borrow_check() {
    runtime_fail("RefCell borrow checks are not implemented");
}

fn runtime_mutex_lock() {
    runtime_fail("Mutex locking is not implemented");
}
