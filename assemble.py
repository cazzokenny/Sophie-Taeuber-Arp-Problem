#!/usr/bin/env python3
"""Restore the original proof ZIP and verify the SHA-256 digest of every part."""
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGET = ROOT / "Minimum-Nine-proof.zip"
EXPECTED = "57c88d3ca248e1fedabd2ccbacb66dabf699fd2b67f0a7ae1af7c4c633fc9a75"
PARTS = (
    "960de16d0b4e7f2d5c607786fac4d6561c3251ee90e5870d63c367e3ffe50a8c",
    "754fe63656fe0c62391c7669728172960ffafd6e60cbbe791c213322362ab903",
    "5ea2ec646994c6eea59eedc4542a06733f336a5f20eb86fe8d1874623c4b5f4b",
    "e10c752e635d223400f6d4cc2c8ef47ebb17909cd4b92739ce3e06dad764e8a1",
)


def assemble():
    if TARGET.exists():
        if hashlib.sha256(TARGET.read_bytes()).hexdigest() != EXPECTED:
            raise SystemExit("Existing ZIP has a different digest. No file was changed.")
        print("The original proof ZIP is already present and verified.")
        return

    archive = bytearray()
    for number, digest in enumerate(PARTS, 1):
        path = ROOT / "proof" / f"{TARGET.name}.{number:03d}"
        if not path.is_file():
            raise SystemExit(f"Missing {path.name}. Download all four parts.")
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"Checksum mismatch for {path.name}. Download this part again.")
        archive.extend(data)

    if hashlib.sha256(archive).hexdigest() != EXPECTED:
        raise SystemExit("The assembled archive failed the SHA-256 check.")
    with TARGET.open("xb") as output:
        output.write(archive)
    print(f"Verified {TARGET.name} ({len(archive):,} bytes).")
    print(f"SHA-256  {EXPECTED}")


if __name__ == "__main__":
    assemble()
