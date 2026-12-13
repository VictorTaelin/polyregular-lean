#!/bin/sh
# Checks every Lean file here, in parallel, in dependency order.
# usage: sh check.sh [jobs]   (objects go to ./.build)
cd "$(dirname "$0")" && mkdir -p .build
{
  printf "all:"; for f in *.lean; do printf " .build/%s.olean" "${f%.lean}"; done; echo
  for f in *.lean; do
    m=${f%.lean}; printf ".build/%s.olean: %s" "$m" "$f"
    for i in $(sed -n "s/^import  *\([A-Za-z0-9_]*\) *$/\1/p" "$f"); do
      [ -f "$i.lean" ] && printf " .build/%s.olean" "$i"
    done
    printf "\n\tLEAN_PATH=.build lean -o \$@ \$<\n"
  done
} > .build/Makefile
make -s -j"${1:-8}" -f .build/Makefile
