import hashlib
from pathlib import Path

from hypothesis import given
from hypothesis import strategies as st

from lean_perf_bench.models import Receipt
from lean_perf_bench.receipts import (
    braces,
    c_functions,
    check,
    ir_decls,
    source_lines,
    verify_source_hash,
)

C = """LEAN_EXPORT uint64_t lp_f(uint64_t x){
_start:
{
if (x) {
return 1;
}
return 0;
}
}
LEAN_EXPORT uint64_t lp_g(uint64_t x);
LEAN_EXPORT uint64_t lp_g(uint64_t x){
return x;
}"""


def test_c_functions_takes_whole_bodies_and_skips_prototypes() -> None:
    out = c_functions(C, ["lp_g"])
    assert out == "LEAN_EXPORT uint64_t lp_g(uint64_t x){\nreturn x;\n}"
    assert c_functions(C, ["lp_f"]).count("\n") == 8


def test_ir_decls_stops_at_the_next_decl_or_trace_header() -> None:
    ir = "[Compiler.IR] [result]\n    def a (x_1 : obj) : obj :=\n      ret x_1\n    def b :=\n      ret 0\n[Compiler.IR] [result]\n    def a._boxed :=\n      ret 1"
    assert ir_decls(ir, ["a"]) == "    def a (x_1 : obj) : obj :=\n      ret x_1"


def test_source_lines_takes_a_braced_block_or_one_line() -> None:
    text = "#define X 1\nstatic int f() {\n  return 0;\n}\nint y;"
    assert (
        source_lines(text, ["#define X", "static int f"])
        == "#define X 1\nstatic int f() {\n  return 0;\n}"
    )


@given(st.lists(st.sampled_from(["{", "}", "x"]), max_size=30))
def test_braces_returns_a_prefix_starting_at_the_line(lines: list[str]) -> None:
    out = braces(["{", *lines], 0)
    assert out == ["{", *lines][: len(out)]
    assert out


def test_verify_source_hash_detects_matching_stale_and_mismatched_paths(tmp_path: Path) -> None:
    src = tmp_path / "lean" / "Foo.lean"
    src.parent.mkdir(parents=True)
    src.write_text("def x := 1\n")
    digest = hashlib.sha256(src.read_bytes()).hexdigest()
    spec = Receipt(
        claim="x compiles",
        section="s",
        kind="c",
        dir="lean",
        module="Foo",
        select=["lp_x"],
        check="CHECK: lp_x",
    )
    good = tmp_path / "good.txt"
    good.write_text(f"receipt: r\nsource: lean/Foo.lean sha256 {digest}\n\nlp_x\n")
    assert verify_source_hash(good.read_text(), tmp_path, spec) is None
    assert check(good, spec, root=tmp_path).status == "PASS"

    src.write_text("def x := 2\n")
    stale = verify_source_hash(good.read_text(), tmp_path, spec)
    assert stale is not None
    assert "stale receipt" in stale
    assert check(good, spec, root=tmp_path).status == "FAIL"

    wrong_path = f"receipt: r\nsource: lean/Bar.lean sha256 {digest}\n\nlp_x\n"
    mismatch = verify_source_hash(wrong_path, tmp_path, spec)
    assert mismatch is not None
    assert "source path" in mismatch
