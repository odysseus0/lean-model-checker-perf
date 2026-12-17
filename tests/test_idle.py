from hypothesis import given
from hypothesis import strategies as st

from lean_perf_bench.idle import busy_processes, cpu_totals, proc_ticks, ps_processes, ps_seconds

jiffies = st.lists(st.integers(0, 10**9), min_size=8, max_size=10)


@given(jiffies)
def test_cpu_totals_partition_the_total(f: list[int]) -> None:
    busy, steal, total = cpu_totals("cpu  " + " ".join(map(str, f)) + "\ncpu0 1 2 3")
    idle = f[3] + f[4]
    assert busy + steal + idle == total == sum(f[:8])
    assert steal == f[7]


def test_proc_ticks_reads_a_command_with_spaces_and_parens() -> None:
    line = "42 (my (odd) cmd) R 1 42 42 0 -1 4194304 10 0 0 0 150 30 0 0 20 0 1 0 5 0 0"
    assert proc_ticks(line) == ("my (odd) cmd", 180)


def test_busy_processes_lists_only_those_above_the_floor() -> None:
    before = {1: ("lake", 0), 2: ("sshd", 0), 3: ("cargo", 0)}
    after = {1: ("lake", 100), 2: ("sshd", 1), 3: ("cargo", 0), 4: ("rustc", 50)}
    assert busy_processes(before, after, 1.0, 100) == ["1 lake 1.00", "4 rustc 0.50"]


@given(st.integers(0, 3), st.integers(0, 23), st.integers(0, 59), st.integers(0, 5999))
def test_ps_seconds_reads_every_form(d: int, h: int, m: int, cs: int) -> None:
    s = cs / 100
    want = d * 86400 + h * 3600 + m * 60 + s
    forms = [f"{d}-{h:02d}:{m:02d}:{s:05.2f}"] if d else []
    forms += [f"{h}:{m:02d}:{s:05.2f}"] if not d else []
    forms += [f"{m}:{s:05.2f}"] if not (d or h) else []
    for f in forms:
        assert abs(ps_seconds(f) - want) < 1e-6


def test_ps_processes_skips_and_names() -> None:
    text = "  1 486:58.02 /sbin/launchd\n  7   0:00.84 /usr/bin/my tool\n  9 0:01.00 x\n"
    got = ps_processes(text, {9})
    assert got == {1: ("launchd", 2921802), 7: ("my tool", 84)}
