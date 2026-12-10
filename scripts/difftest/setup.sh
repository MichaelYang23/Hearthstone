#!/usr/bin/env bash
# Fetch and build the ygopro engine used by the differential test (scripts/difftest/README.md).
#
# Everything goes into .difftest/ (ignored by git): ygopro-core (MIT), the card scripts ygopro-scripts (GPL-2.0:
# used locally only, never committed or distributed with this repository), the card database cards.cdb and
# Lua 5.4.8. The commits are pinned so that a run is reproducible.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
OUT="$ROOT/.difftest"
CORE_COMMIT=5b97f8c4fb567c4e71716f5e11ba0e2a172b1981
SCRIPTS_COMMIT=032545d1b1911be036e1017202eba4fdca112fe7
DATABASE_COMMIT=bb255f454066a056269a24e59c44ef71092f65b5
LUA=lua-5.4.8
LUA_SHA256=4f18ddae154e793e46eeab727c59ef1c0c0c2b744e7b94219710d76f530629ae

mkdir -p "$OUT"
cd "$OUT"

fetch() {  # fetch <dir> <url> <commit>: a shallow checkout of one commit
  local dir=$1 url=$2 commit=$3
  if [ "$(git -C "$dir" rev-parse HEAD 2>/dev/null)" != "$commit" ]; then
    rm -rf "$dir"
    git init -q "$dir"
    git -C "$dir" fetch -q --depth 1 "$url" "$commit"
    git -C "$dir" checkout -q FETCH_HEAD
  fi
}

fetch ygopro-core https://github.com/Fluorohydride/ygopro-core.git "$CORE_COMMIT"
fetch ygopro-scripts https://github.com/Fluorohydride/ygopro-scripts.git "$SCRIPTS_COMMIT"

if [ ! -f cards.cdb ]; then
  rm -rf ygopro-database
  git init -q ygopro-database
  git -C ygopro-database fetch -q --depth 1 --filter=blob:none https://github.com/mycard/ygopro-database.git \
    "$DATABASE_COMMIT"
  git -C ygopro-database checkout -q FETCH_HEAD -- locales/zh-CN/cards.cdb
  cp ygopro-database/locales/zh-CN/cards.cdb cards.cdb
fi

if [ ! -d "$LUA" ]; then
  curl -sSL -o "$LUA.tar.gz" "https://www.lua.org/ftp/$LUA.tar.gz"
  echo "$LUA_SHA256  $LUA.tar.gz" | sha256sum -c -
  tar xzf "$LUA.tar.gz"
fi

# Lua is compiled as C++, as ygopro-core's own build does (premake/lua.lua).
if [ ! -f libocgcore.so ]; then
  rm -rf obj && mkdir obj
  for f in "$LUA"/src/*.c; do
    case "$(basename "$f")" in lua.c|luac.c|linit.c|onelua.c) continue ;; esac
    g++ -x c++ -O2 -fPIC -DLUA_USE_LINUX -c "$f" -o "obj/lua_$(basename "$f" .c).o" &
  done
  wait
  for f in ygopro-core/*.cpp; do
    g++ -std=c++14 -O2 -fPIC -DLUA_USE_LINUX -I"$LUA/src" -c "$f" -o "obj/core_$(basename "$f" .cpp).o" &
  done
  wait
  g++ -shared -o libocgcore.so obj/*.o
fi
echo "ygopro engine ready in $OUT"
