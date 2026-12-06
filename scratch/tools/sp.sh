#!/bin/bash
# usage: sp.sh '<remote command run in rust-pq-sp/rust>' — sync sp-wt to the box and run
S=/private/tmp/claude-502/-Users-alpharush-dev-rust-pq/f1dfbf5b-7e9a-447f-879f-0b1b09c2c711/scratchpad
rsync -az --exclude '.git' --exclude '.tools/' --exclude '.lake/' --exclude 'target*/' --exclude '.DS_Store' -e 'ssh -o BatchMode=yes -o StrictHostKeyChecking=accept-new' $S/sp-wt/ ubuntu@pq-perf:rust-pq-sp/ && ssh -o BatchMode=yes ubuntu@pq-perf "export PATH=\$HOME/.cargo/bin:\$PATH; cd rust-pq-sp/rust && $1"
