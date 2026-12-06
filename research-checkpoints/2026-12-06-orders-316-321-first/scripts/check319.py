from pathlib import Path
from marked import evaluate
p=Path(__file__).resolve().parents[1]/'certificates'
q=[s for s in (p/'rank-one.txt').read_text().splitlines() if s.startswith('survivor 319 ') and s.endswith(': retain')]
assert q==['survivor 319 41 42 integer (11, 29, 44) (6, 28, 284) 295 : retain']
assert evaluate((319,41,42,(11,29,44),(6,28,284),295))
