"""Emit the exact first K kept rows of a generator+screen pipeline."""
import subprocess,sys
from itertools import islice
g,s,cut,first,keep=sys.argv[1:]
keep=int(keep)
assert keep>0
with subprocess.Popen([g,"192_21_22_5",cut,cut,first,first],stdout=subprocess.PIPE) as gen:
    with subprocess.Popen([s,"61","60","keep"],stdin=gen.stdout,stdout=subprocess.PIPE) as screened:
        gen.stdout.close()
        last=-1
        for line in islice(screened.stdout,keep):
            idx=int(line.split(b"\t",1)[0])
            assert idx>last and line.endswith(b"\n")
            last=idx
            sys.stdout.buffer.write(line)
            keep-=1
        assert keep==0,"too few kept rows"
        screened.stdout.close()
        assert screened.wait() in (0,-13),"screen failed before cutoff"
    assert gen.wait() in (0,-13),"generator failed before cutoff"
