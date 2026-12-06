# Order 300: weight-nine and weight-ten hosts are excluded by the rank-five projector

The three complete multipartite component types forced by weights 9 or 10 cannot occur. This eliminates three more ordinary marked-edge modes from the degree-37/38 spectrum: 22 remain, and the spectrum is still open.

Run `sh replay.sh` with C++17 and Python 3. For each nonempty family of half-integral projections the C++ script checks a rank obstruction modulo 101 for every possible integer-pair count matrix. Python checks the output counts and updates the ordinary [roster](certificates/remaining.jsonl). The proof also treats the empty half-family analytically.
