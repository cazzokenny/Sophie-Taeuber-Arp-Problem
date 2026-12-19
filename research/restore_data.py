"""Reconstruct the checked eight-piece trace stream after a fresh download."""
from pathlib import Path
from hashlib import sha256

root = Path(__file__).resolve().parent
target = root / 'verification/algebra/traces8.xz'
digest = 'fc5ac7d84329eec813d1569e13e2d0b934acd00c626e4b94117928418f035012'
parts = [
    ('data/traces8.xz.part0', 'd28137c63115481e5f4c7a58567c2d6ec1d52a79fca608a74a5e32900597f094'),
    ('data/traces8.xz.part1', 'c533546b59fdafefe2e7515148f451cead2e12b812bcd63b9a1b36e594642c98'),
]

def assemble():
    if target.is_file():
        if sha256(target.read_bytes()).hexdigest() != digest:
            raise ValueError('The existing trace stream differs. Preserving the file.')
        return
    data = bytearray()
    for name, expected in parts:
        content = (root / name).read_bytes()
        if sha256(content).hexdigest() != expected:
            raise ValueError('Bad part ' + name)
        data.extend(content)
    if sha256(data).hexdigest() != digest:
        raise ValueError('Trace stream did not match the archived checksum')
    with target.open('xb') as out:
        out.write(data)
    print('Restored',target.relative_to(root),digest)

if __name__ == '__main__':
    assemble()
