from pathlib import Path
import hashlib, resource, subprocess, sys
base, fast, fixtures = sys.argv[1:]
for line in Path(fixtures).read_text().splitlines():
    cut,first,count,want=line.split()
    times=[]
    for program in (base,fast):
        before=resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime
        h=hashlib.sha256()
        with subprocess.Popen([program,"192_21_22_5",cut,cut,first,first],
                              stdout=subprocess.PIPE,stderr=subprocess.DEVNULL) as p:
            for _ in range(int(count)):
                row=p.stdout.readline()
                assert row.endswith(b'\n'),(cut,first,program)
                h.update(row)
            p.stdout.close()
            assert p.wait() in (0,-13)
        assert h.hexdigest()==want,(cut,first,count,program,h.hexdigest())
        times.append(resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime-before)
    print(cut,first,count,want,*[round(v,3) for v in times],flush=True)
