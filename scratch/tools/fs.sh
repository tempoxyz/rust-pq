#!/bin/bash
# usage: fs.sh '<remote command run in rust-pq-fs/rust>' — sync fs-wt to the box and run
S=/private/tmp/claude-502/-Users-alpharush-dev-rust-pq/f1dfbf5b-7e9a-447f-879f-0b1b09c2c711/scratchpad
rsync -az --exclude '.git' --exclude '.tools/' --exclude '.lake/' --exclude 'target*/' --exclude '.DS_Store' --exclude 'rust/examples/prof.rs' --exclude 'rust/examples/levers.rs' -e 'ssh -o BatchMode=yes' $S/fs-wt/ ubuntu@pq-fault:rust-pq-fs/ && ssh -o BatchMode=yes ubuntu@pq-fault "export PATH=\$HOME/.cargo/bin:\$HOME/.elan/bin:\$PATH; cd rust-pq-fs/rust && $1"
