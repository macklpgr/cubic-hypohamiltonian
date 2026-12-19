set -eu
mkdir -p data
for i in 10 12 14 16 18 20 22; do
  curl -fsSL --max-time 30 "https://sites.flinders.edu.au/flinders-hamiltonian-cycle-project/wp-content/uploads/sites/18/2020/01/${i}_NH.zip" -o "data/f$i.zip"
  python3 - "$i" <<'PYZIP'
import sys,zipfile,pathlib
n=int(sys.argv[1])
count={10:2,12:5,14:35,16:219,18:1666,20:14498,22:148790}[n]
with zipfile.ZipFile(f'data/f{n}.zip') as archive:
    seq=[x for x in archive.namelist() if x.endswith('.g6') and not x.split('/')[-1].startswith('.')]
    assert len(seq)==1
    rows=archive.read(seq[0]).splitlines()
    assert len(rows)==count and all(len(x)==1+(n*(n-1)+11)//12 and x[0]==63+n for x in rows)
    pathlib.Path(f'data/f{n}.g6').write_bytes(b'\n'.join(rows)+b'\n')
PYZIP
  rm "data/f$i.zip"
  wc -l "data/f$i.g6"
done
