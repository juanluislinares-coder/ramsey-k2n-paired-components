#!/usr/bin/env bash
# Read the separate Zenodo data archive with the signed-off sources.
set -euo pipefail
cd "$(dirname "$0")/.."
base="$PWD"
archive=${1:-Datos_14_v1.0.0.zip}
mkdir -p build
dir=$(mktemp -d "$base/build/audit14.XXXXXXXX")
echo "$dir"
unzip -q "$archive" -d "$dir"
cd "$dir"
export LC_ALL=C
shasum -a 256 -c "$base/recuento/DATOS.sha256" > sums.log
test "$(grep -c ': OK' sums.log)" -eq 234
"${CXX:-c++}" -O3 -std=c++20 "$base/recuento/clases.cpp" -o clases
"${CC:-cc}" -O3 -std=c11 "$base/recuento/filas.c" -o filas
./clases datos/signos14.txt
awk -f "$base/recuento/cobertura.awk" datos/registro/*.txt datos/U14.txt
mkdir -p build
cp datos/signos14.txt build/
# Use the project's toolchain even outside the source directory.
cd "$base"
nice -n 10 lean --run recuento/Validar.lean "$dir/datos"
cd "$dir"
if [[ ${2:-quick} == full ]]; then
  unset SIM FILA PARTE
  for ((k=0;k<1198;k++)); do
    if [[ $k == 446 ]]; then
      SIM=datos/aut14_446.txt LISTA="$k.out" ./filas "$k" 1198 0 0 64 x > "$k.log"
    elif [[ $k == 425 || $k == 442 ]]; then
      FILA=0 LISTA="$k.out" ./filas "$k" 1198 0 0 60 x > "$k.log"
    else
      LISTA="$k.out" ./filas "$k" 1198 0 0 64 x > "$k.log"
    fi
    grep -q 'hechas 1, cortadas 0,' "$k.log"
    echo "OK $k"
  done
  cat [0-9]*.out | sort > generated.txt
  cmp generated.txt datos/U14.txt
  echo 'Full traversal matches the archive.'
fi
