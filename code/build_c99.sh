#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

SRC="certify_plap_dr.c"
FLAGS="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin"

{
gcc --version | head -n 1
gcc -O0 $FLAGS "$SRC" -o cert_O0
gcc -O2 $FLAGS "$SRC" -o cert_O2
gcc -O1 -g -fsanitize=undefined -fno-omit-frame-pointer $FLAGS "$SRC" -o cert_san

FMA_O0=$(objdump -d cert_O0 | grep -Ec '\bv?fn?m(add|sub)' || true)
FMA_O2=$(objdump -d cert_O2 | grep -Ec '\bv?fn?m(add|sub)' || true)
echo "FMA=$FMA_O0 (O0), FMA=$FMA_O2 (O2)"
test "$FMA_O0" -eq 0
test "$FMA_O2" -eq 0

LIBM_O0=$(readelf -d cert_O0 | grep -c 'libm' || true)
LIBM_O2=$(readelf -d cert_O2 | grep -c 'libm' || true)
LIBM_SAN=$(readelf -d cert_san | grep -c 'libm' || true)
echo "libm_needed: O0=$LIBM_O0, O2=$LIBM_O2, SAN=$LIBM_SAN (zero-libm)"
test "$LIBM_O0" -eq 0
test "$LIBM_O2" -eq 0
test "$LIBM_SAN" -eq 0

./cert_O0 > out_O0.txt
./cert_O2 > out_O2.txt
./cert_san > out_san.txt

H0=$(sha256sum out_O0.txt | awk '{print $1}')
H2=$(sha256sum out_O2.txt | awk '{print $1}')
HS=$(sha256sum out_san.txt | awk '{print $1}')
echo "SHA256(O0)  = $H0"
echo "SHA256(O2)  = $H2"
echo "SHA256(SAN) = $HS"
test "$H0" = "$H2"
test "$H0" = "$HS"
echo "-O0 == -O2 == UBSan (byte-identical)"

./cert_O2 --selftest
./cert_san --selftest

cat out_O2.txt
} | tee c99_cert.txt

rm -f cert_O0 cert_O2 cert_san out_O0.txt out_O2.txt out_san.txt
