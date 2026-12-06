from pathlib import Path
import contextlib,io
s=Path(__file__).with_name('ordinary.py').read_text()
# keep the function definitions and stop before the diagnostic driver
s=s[:s.index("if __name__=='__main__':")]
s=s.replace("if valid is not None and not any(tuple(sorted((A,x))) in valid and tuple(sorted((B,x))) in valid for x in range(1,60)):U-=A-1","if bip or (valid is not None and not any(tuple(sorted((A,x))) in valid and tuple(sorted((B,x))) in valid for x in range(1,60))):U-=A-1")
exec(s)
def get(row,is_bip):
 global bip,valid
 bip=is_bip;valid=None
 for _ in range(10):
  with contextlib.redirect_stdout(io.StringIO()):r=evaluate(row)
  new={(A,B) for _,A,B in r}
  if new==valid:return new
  valid=new
 return valid