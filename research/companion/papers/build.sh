#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export TEXINPUTS=".:..:${TEXINPUTS:-}:"
if [ "$#" = 0 ];then set -- [1-9][0-9]-*/;fi
for d in "$@";do
 (cd "$d"
 for loop in 1 2; do xelatex -interaction=nonstopmode -halt-on-error paper.tex > build.log || { tail -18 build.log;exit 1; }; done
 echo "$d"; grep -E '^Output written|^!|^Overfull|^LaTeX Warning:|Missing character' build.log |head -8)
done
