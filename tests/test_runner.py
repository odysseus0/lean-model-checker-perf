from pathlib import Path

from lean_perf_bench import summary
from lean_perf_bench.claims import check
from lean_perf_bench.execute import Outcome
from lean_perf_bench.models import Claim, Experiment, IdleCheck, Machine, Result, Variant
from lean_perf_bench.runner import run
from lean_perf_bench.summary import frame

UNCHECKED = lambda: IdleCheck(time="t", checked=False)  # noqa: E731
MACHINE = Machine(name="test", cpu="", cores=4, kernel="", toolchains={})


def fake(
    argv: list[str], *, cores: list[int], env: dict[str, str], events: str, window: str
) -> Outcome:
    ns = {"fast": 100.0, "slow": 250.0}[Path(argv[0]).name]
    states = 1000
    return Outcome(
        0,
        {"states": str(states), "ns_per_state": str(ns)},
        {"instructions:u": ns * 4 * states, "cycles:u": ns * 2 * states},
        {"walltime": ns * states / 1e9},
    )


EXPERIMENT = Experiment(
    title="t",
    section="s",
    rounds=4,
    args=["6"],
    variants=[Variant(label="fast", program="fast"), Variant(label="slow", program="slow")],
)


def result():
    return run(
        "t",
        EXPERIMENT,
        {"fast": Path("fast"), "slow": Path("slow")},
        MACHINE,
        fake,
        seed=3,
        idle=UNCHECKED,
        windows={"fast": "search", "slow": "search"},
    )


def test_run_records_every_round_and_its_order():
    r = result()
    assert len(r.runs) == 8
    assert [x.label for x in r.runs] == [label for order in r.orders for label in order]


def test_metrics_are_per_state():
    df = frame(result(), EXPERIMENT)
    assert set(df.filter(df["label"] == "slow")["instructions"].to_list()) == {1000.0}
    assert set(df["ipc"].to_list()) == {2.0}


def test_ratio_claim_passes_inside_its_band_and_fails_outside():
    df = frame(result(), EXPERIMENT)
    inside = Claim(
        text="", kind="ratio", experiment="t", of="slow", to="fast", band={"low": 2, "high": 3}
    )
    outside = Claim(
        text="", kind="ratio", experiment="t", of="slow", to="fast", band={"low": 3, "high": 4}
    )
    assert check(inside, df).status == "PASS"
    assert check(outside, df).status == "FAIL"


def test_compilers_groups_experiments_by_the_compiler_leanc_called() -> None:
    def result(leanc: str) -> Result:
        machine = MACHINE.model_copy(update={"toolchains": {"leanc": leanc}})
        return Result(experiment="e", started="", machine=machine, seed=0, orders=[], runs=[])

    got = summary.compilers({"a": result("clang"), "b": result("gcc"), "c": result("clang")})
    assert got == {"clang": ["a", "c"], "gcc": ["b"]}
