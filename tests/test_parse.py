from hypothesis import given
from hypothesis import strategies as st

from lean_perf_bench.parse import pairs, perf_csv

events = st.dictionaries(
    st.from_regex(r"[a-z][a-z0-9-]{0,12}:u", fullmatch=True),
    st.integers(0, 2**60),
    max_size=6,
)


@given(events)
def test_perf_csv_reads_back_what_perf_writes(counts: dict[str, int]):
    text = "\n".join(f"{v},,{k},1000,100.00,," for k, v in counts.items())
    got = perf_csv(text)
    assert {k: v for k, v in got.items() if not k.startswith("running:")} == {
        k: float(v) for k, v in counts.items()
    }
    assert all(got[f"running:{k}"] == 100.0 for k in counts)


def test_perf_csv_leaves_out_uncounted_events():
    text = "<not counted>,,r5f:u,0,0.00,,\n12,,cycles:u,1,100.00,,"
    assert perf_csv(text) == {"cycles:u": 12.0, "running:cycles:u": 100.0}


def test_pairs_reads_a_checker_line():
    line = "n=6 states=1827936 transitions=6803688 violations=0 time=0.154s ns_per_state=84.5"
    got = pairs(line)
    assert got["states"] == "1827936"
    assert got["time"] == "0.154"
    assert got["ns_per_state"] == "84.5"


def test_pairs_reads_raw_event_names():
    assert pairs("cycles=10 5f:0:1=7")["5f:0:1"] == "7"


def test_perf_csv_reads_metric_group_values():
    text = (
        "1200,,de_src_op_disp.all:u,1000,100.00,23.5,%  retiring\n,,,,,61.2,%  backend_bound_memory"
    )
    got = perf_csv(text)
    assert got["metric:retiring"] == 23.5
    assert got["metric:backend_bound_memory"] == 61.2
