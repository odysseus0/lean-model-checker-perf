# Model: Peterson's filter lock for N processes

Parameter: N >= 2, the number of processes, numbered 0 .. N-1.

## State

- pc[i] in {0, 1, 2, 3} for each process i (0 idle, 1 announce, 2 wait, 3 critical).
- level[i] in {0, .., N-1} for each process i.
- victim[l] in {0, .., N-1} for each level l in {0, .., N-1}.

Initial state: every pc, level and victim entry is 0. Exactly one initial state.

## Transitions

Each process i may take at most one step from a state, chosen by pc[i]:

- pc[i] = 0: set level[i] := 1 and pc[i] := 1.
- pc[i] = 1: let l = level[i]; set victim[l] := i and pc[i] := 2.
- pc[i] = 2: let l = level[i].
  - If some process k != i has level[k] >= l, and victim[l] = i: process i is
    blocked and has no step.
  - Otherwise, if l = N-1: set pc[i] := 3.
  - Otherwise: set level[i] := l+1 and pc[i] := 1.
- pc[i] = 3: set pc[i] := 0 and level[i] := 0.

All other components are unchanged by a step.

## Property

Mutual exclusion: in no reachable state do two or more processes have pc = 3.

## What to compute

Breadth-first search over the reachable states from the initial state.

- states: the number of distinct reachable states (a state is the whole
  tuple pc, level, victim).
- transitions: the number of steps taken from all reachable states, counting
  every enabled (state, process) pair once, whether or not it leads to a new
  state.
- violations: the number of reachable states that break mutual exclusion.

Output one line: `n=<N> states=<S> transitions=<T> violations=<V>`
(extra fields after these, such as timing, are fine).

## Expected results

| N | states | transitions | violations |
|---|---|---|---|
| 4 | 4752 | 13080 | 0 |
| 5 | 88560 | 286985 | 0 |
| 6 | 1827936 | 6803688 | 0 |
