"""Recreate the revision 2 ZIP from the checked manifest. Never overwrite files."""
from hashlib import sha256
from pathlib import Path
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED


def payload():
    root = Path(__file__).resolve().parent
    manifest = (root / "SHA256SUMS").read_bytes()
    files = {"SHA256SUMS": manifest}
    for row in manifest.decode().splitlines():
        digest, name = row.split("  ", 1)
        path = root / name
        if (
            name in files
            or path.relative_to(root).as_posix() != name
            or not path.resolve().is_relative_to(root)
            or ".." in path.parts
            or path.is_symlink()
        ):
            raise ValueError(name)
        data = path.read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError("Checksum mismatch for " + name)
        files[name] = data
    return files


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 -B repack.py NEW.zip")
    dest = Path(sys.argv[1])
    files = payload()
    with ZipFile(dest, "x") as archive:
        for name, data in sorted(files.items()):
            entry = ZipInfo("Cubic-girth-v2/" + name, (2026, 12, 19, 12, 0, 0))
            entry.create_system = 3
            entry.external_attr = (
                0o100755 if name.endswith(".sh") or data.startswith(b"#!") else 0o100644
            ) << 16
            archive.writestr(entry, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    print(sha256(dest.read_bytes()).hexdigest(), dest)
