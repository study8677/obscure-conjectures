#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cd "$(dirname "$0")"
d=.replay-build
mkdir -p "$d"
g++ -std=c++17 -O3 gram_frames.cpp -o "$d/gram"
g++ -std=c++17 -O3 spectral_candidates.cpp -o "$d/spectra"
g++ -std=c++17 -O3 spectrum_by_degree_counts.cpp -o "$d/counts"
g++ -std=c++17 -O3 verify_cap_fast.cpp -o "$d/verifycapfast"
(
 cd ../certificates
 sha256sum -c CHUNKS.sha256
 cat chunk-* > "../replay/$d/certificates.tar.zst"
 (cd "../replay/$d" && sha256sum -c ../../certificates/ARCHIVE.sha256)
)
zstd -dc "$d/certificates.tar.zst" | tar -xf -
"$d/spectra" 180 180 > SCREEN_161_180.out
"$d/spectra" 181 188 > SCREEN_181_188.out
"$d/counts" 180 183 > COUNT_178_183.out
"$d/counts" 184 188 > COUNT_184_188.out
cmp <(grep -E '^(order|survivor) ' SCREEN_161_180.out|sort) <(grep -E '^(order|survivor) 180 ' COUNT_178_183.out|sort)
python3 check_spectra.py
while read -r c; do
 [[ "$c" < "187_" ]] || continue
 "$d/gram" "$c" > "GRAM_$c.in"
done < <(cat START_180.list START_184_188.list; printf '%s\n' \
 180_23_25_4 180_24_25_4 180_26_28_4 180_27_28_4 180_30_31_4 182_36_37_2)
for c in 180_23_25_4 180_24_25_4 180_26_28_4 180_27_28_4 180_30_31_4; do
 case "$c" in
 180_23*) args=(4 90 90 8 12 450 1);;
 180_24*) args=(4 176 4 9 12 408 1);;
 180_26*) args=(4 106 74 14 16 667 13);;
 180_27*) args=(4 36 144 8 26 1008 1);;
 180_30*) args=(4 28 152 38 63 2660 1);;
 esac
 "$d/verifycapfast" "${args[@]}" "GRAM_$c.in" "CAP_$c.out" > "RED_$c.in"
done
bash verify_order180.sh
bash verify_181_186.sh
echo "PASS: replayed every stored certificate for the order interval 180–186."
