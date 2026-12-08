#!/bin/sh
set -eu

cd "$(dirname "$0")/.."
project_dir=$(pwd -P)
upstream_dir="$project_dir/vendor/openai-math"
deps_dir="$project_dir/.lake/openai-packages"
patch_dir="$upstream_dir/lean/patches"

mkdir -p "$deps_dir"

# Use a temporary checkout so an interrupted download can be retried.
scratch=$(mktemp -d "$deps_dir/download.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
trap 'exit 1' HUP INT TERM

checkout() {
  name=$1
  url=$2
  rev=$3
  patch="$patch_dir/$4-lean4341.patch"
  if [ ! -f "$patch" ]; then
    printf '%s\n' "Missing $patch. Initialize the OpenAI submodule and include this patch in its checkout." >&2
    exit 1
  fi
  dest="$deps_dir/$name"
  if [ -d "$dest/.git" ]; then
    actual=$(git -C "$dest" rev-parse HEAD)
    if [ "$actual" != "$rev" ]; then
      printf '%s\n' "$dest is at $actual; expected $rev" >&2
      exit 1
    fi
    if ! git -C "$dest" apply --reverse --check "$patch" 2>/dev/null; then
      git -C "$dest" apply --whitespace=nowarn "$patch"
    fi
    return
  fi
  if [ -e "$dest" ]; then
    printf '%s\n' "$dest already exists and is not a Git checkout." >&2
    exit 1
  fi
  tmp="$scratch/$name"
  git init -q "$tmp"
  git -C "$tmp" remote add origin "$url"
  git -C "$tmp" fetch --quiet --depth=1 origin "$rev"
  git -C "$tmp" checkout --quiet --detach FETCH_HEAD
  git -C "$tmp" apply --whitespace=nowarn "$patch"
  mv "$tmp" "$dest"
}

# These are the three external libraries in the transitive source imports of
# CompanionStretch, with the same pins as the OpenAI Lake workspace.
checkout FixedPointTheorems https://github.com/harfe/fixed-point-theorems-lean4.git \
  770940ddf9878cf61952ed53d910b92bca841838 fixed-point-theorems
checkout Lemmata https://github.com/ZIB-IOL/lemmata.git \
  a2dd430f283febd755a6ee6932d0b0fdabfb330c lemmata
checkout PrimeNumberTheoremAnd https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git \
  c39a751132c88b6e8080b74c74023fd95b3d8be0 PrimeNumberTheoremAnd

"$project_dir/scripts/stage-openai-source.py"
