from hypothesis import given
from hypothesis import strategies as st

from lean_perf_bench.receipts import braces, c_functions, ir_decls, source_lines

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
