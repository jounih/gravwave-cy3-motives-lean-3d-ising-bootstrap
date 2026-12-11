"""Verify the manuscript, regenerate its graphics and replay the two Lean proofs."""

import hashlib
import json
from os import environ
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE


def require(test, message):
    if not test:
        raise ValueError(message)


def sources():
    data = {}
    for line in (HERE / "sources.sha256").read_text().splitlines():
        digest, name = line.split("  ")
        path = ROOT / name
        raw = path.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == digest, f"source hash: {name}")
        if path.suffix == ".txt":
            data[path.parent.name.split("_")[1] + "/" + path.stem] = json.loads(raw)
    return data


def tables(data):
    """Complete TeX table bodies including column labels, derived in source order."""

    def table(header, rows):
        return "\n".join(
            [
                r"\toprule",
                " & ".join(header) + r" \\",
                r"\midrule",
                *[" & ".join(f"${cell}$" for cell in row) + r" \\" for row in rows],
                r"\bottomrule",
            ]
        )

    k3 = data["1018/arithmetic"]["picard"]
    rank = [
        (t, r["CM_discriminant"], r["geometric_picard"])
        for t, r in k3.items()
        if "CM_discriminant" in r
    ]
    witness = []
    for x, s in data["1024/frobenius"]["slices"].items():
        row = next(r for r in s["rows"] if r["irreducible_over_Q"])
        witness.append((x, len(s["rows"]), row["p"], row["trace"], row["euler"][2]))
    return [
        table([r"Banana $t$", r"CM discriminant $D$", r"Geometric $\rho$"], rank),
        table(
            [r"Kinematic $x$", r"Good primes", r"Witness $p$", r"$a_p$", r"$b_p$"],
            witness,
        ),
    ]


def audit_functional(data):
    sys.path.insert(0, str(ROOT / "analysis"))
    import probe_1024_crossing as jets

    crossing = data["1024/crossing"]
    F, charts = jets.certificates()
    require(
        jets.COEFFICIENTS == crossing["functional"], "mixed functional coefficients"
    )
    require(
        str(jets.SIGMA) == crossing["external_dimension"]
        and str(jets.CUT) == crossing["strict_cut"],
        "external dimension and gap",
    )
    require(
        str(F.subs({jets.Y: 0, jets.J: 0})) == crossing["identity"], "identity response"
    )
    tex = (HERE / "main.tex").read_text()
    printed = re.search(r"\(([-\d,\s]+)\)\.\s*\\\]", tex)
    require(printed and list(map(int, printed[1].split(","))) == jets.COEFFICIENTS,
            "printed Taylor functional")
    entries = sum(len(row) for _, _, pieces in charts for _, _, _, net in pieces for row in net)
    require(entries == crossing["positive_bernstein_entries"] and f"={entries}$" in tex,
            "printed Bernstein coefficient count")
    require(crossing["pole_approximation"] is False
            and crossing["lean_theorem"] == "AstraIsing1024.scalarGap", "formal boundary")
    generated = jets.lean_source(charts) + jets.homogeneous_source(F, charts)
    require(
        (ROOT / "lean/AstraIsingMixed1024.lean").read_text().startswith(generated),
        "physical jets do not generate the checked Lean polynomial",
    )


def audit_local_data(data):
    import sympy as sp
    from decimal import Decimal

    mat = data["1024/periods"]["levelt_matrices"]
    A, B, C = (sp.Matrix(mat[k]) for k in ("A_infinity", "B_zero", "A_inverse_B"))
    I = sp.eye(4)
    require(
        A * C == B and (C - I).rank() == 1 and (C - I) ** 2 == sp.zeros(4),
        "conifold monodromy",
    )
    for N in (A + I, B - I):
        require(N**4 == sp.zeros(4) and N**3 != sp.zeros(4), "length-four block")
    hgm = data["1024/frobenius"]
    require(
        hgm["pari_parameters"] == [4, 3, [1, 1, 1, 1], 0, 256]
        and hgm["hodge_slopes"] == list(range(4)),
        "Hodge data",
    )
    times = [s["full_euler_cpu_ms"] for s in hgm["slices"].values()]
    require(
        (min(times), max(times)) == (18, 41)
        and hgm["levels"] == [1, 64]
        and (hgm["weight4_forms"], hgm["weight2_forms"]) == (99, 49),
        "scope of modular comparison",
    )
    periods = data["1018/periods"]
    amp = Decimal(periods["full_banana_s1_Bessel"])
    require(
        abs(amp - Decimal(periods["full_banana_s1_PF"])) < Decimal("1e-30"),
        "full banana period",
    )
    require(
        format(amp, ".30f") in (HERE / "main.tex").read_text(), "printed full integral"
    )
    scan = data["1018/refinement"]
    require(
        scan["grid_size"] == 4093
        and scan["scans"]["0.5181489"]["bracket"] == [1.413, 1.414],
        "refined grid bracket",
    )
    active = data["1018/extremal"]["active"]
    for spin, dims in (
        ("0", [1.413, 1.414, 3.86, 3.88]),
        ("2", [3]),
        ("4", [5, 5.0625, 5.065]),
    ):
        require(
            [r["dimension"] for r in active[spin]][: len(dims)] == dims,
            "extremal contacts",
        )
    require(
        Fraction(data["1018/certified_bounds"]["curve"]["0.5181489"])
        == Fraction(99, 1120) * (32 * Fraction("0.5181489") + 13),
        "cubic specialization",
    )


def audit_counter(tmp, data):
    import sympy as sp

    exe = tmp / "point_counter"
    subprocess.run(
        [
            "cc",
            "-std=c11",
            "-O3",
            str(ROOT / "rkc/gravwave_banana_frobenius_1018.c"),
            "-o",
            str(exe),
        ],
        check=True,
    )
    params = []
    for p in (5, 7, 11, 13):
        L = next(
            n
            for n in range((p - 1) ** 4 + 1, 2 * (p - 1) ** 4)
            if n % p == 1 and sp.isprime(n)
        )
        root = pow(int(sp.primitive_root(L)), (L - 1) // p, L)
        params.append(f"{p} {L} {root}")
    result = subprocess.run(
        [str(exe)],
        input="\n".join(params) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    expected = data["1018/arithmetic"]["histograms"]
    seen = set()
    for line in result.stdout.splitlines():
        p, m, *bins = map(int, line.split())
        require(bins == expected[f"{p}/{m}"], "native counter")
        seen.add((p, m))
    require(seen == set(product((5, 7, 11, 13), (3, 4, 5))), "native coverage")


def audit(data):
    import sympy as sp

    arithmetic = data["1018/arithmetic"]
    for p in (5, 7, 11, 13):
        inv = [0] + [pow(i, -1, p) for i in range(1, p)]
        for m in (3, 4, 5):
            bins = [0] * p
            for xs in product(range(1, p), repeat=m - 1):
                bins[(1 + sum(xs)) * (1 + sum(inv[x] for x in xs)) % p] += 1
            require(bins == arithmetic["histograms"][f"{p}/{m}"], "direct torus count")
    match = next(m for m in arithmetic["modular_matches"] if m["t"] == "-1/7")
    forms = arithmetic["matched_forms"]
    rows = arithmetic["cy"]["-1/7"]
    require(
        set(map(int, rows)) == set(match["primes"]) == set(sp.primerange(3, 102)) - {7},
        "banana primes",
    )
    for p in match["primes"]:
        f = forms[match["w4"]]["a"][p]
        g = p * forms[match["w2"]]["a"][p]
        require(
            rows[str(p)]["polynomial"]
            == [1, -f - g, 2 * p**3 + f * g, -(p**3) * (f + g), p**6],
            "banana split",
        )
    slices = data["1024/frobenius"]["slices"]
    require(
        set(map(Fraction, slices))
        == {Fraction(i, j) for j in range(2, 7) for i in range(1, j)},
        "slices",
    )
    require(sum(len(s["rows"]) for s in slices.values()) == 241, "coverage")
    T = sp.Symbol("T")
    witnesses = {tuple(next(r["euler"] for r in s["rows"] if r["irreducible_over_Q"])) for s in slices.values()}
    require(len(witnesses) == 2, "distinct first obstructions")
    for coeffs, modulus, target in (
        ([1, 16, 238, 5488, 117649], 3, T**4 + T**3 + T**2 + T + 1),
        ([1, -12, 78, -12 * 13**3, 13**6], 5, T**4 - T**3 + 2*T**2 + 2*T - 1),
    ):
        local = sp.Poly.from_list(coeffs[::-1], T, modulus=modulus).monic()
        require(tuple(coeffs) in witnesses and local == sp.Poly(target, T, modulus=modulus)
                and local.is_irreducible, "printed finite-field obstruction")
    for x, s in slices.items():
        z = Fraction(x) ** 4
        bad = 2 * z.numerator * z.denominator * (z.denominator - z.numerator)
        require(
            [r["p"] for r in s["rows"]]
            == [p for p in sp.primerange(2, 102) if bad % p],
            "good primes",
        )
        require(s["matches"] == [], "modular search")
        for r in s["rows"]:
            p, a, P = r["p"], r["trace"], r["euler"]
            require(
                P == [1, -a, P[2], -(p**3) * a, p**6] and a * a <= 16 * p**3,
                "Euler reciprocity",
            )
            require(
                sp.Poly.from_list(P[::-1], T, domain=sp.QQ).is_irreducible
                == r["irreducible_over_Q"],
                "quartic factorization",
            )
        entry = data["1024/periods"]["regular_period"][x]
        n = entry["last_n"]
        partial = sum(comb(2 * k, k) ** 4 * (z / 256) ** k for k in range(n + 1))
        tail = Fraction(entry["absolute_tail_upper"])
        first = comb(2 * n + 2, n + 1) ** 4 * (z / 256) ** (n + 1)
        require(tail >= first / (1 - z), "tail majorant")
        rounded = Fraction(entry["value"]) * 10**30
        require(
            round(partial * 10**30) == rounded == round((partial + tail) * 10**30),
            "period enclosure",
        )
    tex = (HERE / "main.tex").read_text()
    bodies = re.findall(
        r"\\begin\{tabular\}\{[^{}]*\}\s*\n(.*?)\n\\end\{tabular\}", tex, re.S
    )
    require(
        bodies == tables(data) and tex.count(r"\begin{tabular}") == len(bodies),
        "table transcription",
    )


def run(args, cwd, env, quiet=False):
    out = subprocess.run(
        args,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if out.returncode or (
        quiet and re.search(r"warning:|error:|sorryAx", out.stdout, re.I)
    ):
        raise RuntimeError(f"{args[0]} failed\n{out.stdout[-4000:]}")
    return out.stdout


def main():
    data = sources()
    audit(data)
    audit_local_data(data)
    audit_functional(data)
    env = {
        **environ,
        "ELAN_TOOLCHAIN": "leanprover/lean4:v4.36.0",
        "SOURCE_DATE_EPOCH": "1760000000",
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        audit_counter(tmp, data)
        env["LEAN_PATH"] = td
        require(
            "version 4.36.0," in run(["lean", "--version"], tmp, env), "Lean version"
        )
        for module in ("AstraGravWaveAndBootstrap1018", "AstraIsingMixed1024"):
            src = ROOT / "lean" / (module + ".lean")
            code = src.read_text()
            require(
                re.findall(r"^import (.+)$", code, re.M) == ["Init"],
                "unexpected import",
            )
            require(
                not re.search(r"\b(sorry|axiom|native_decide)\b|@\[extern", code),
                "unexpected trust primitive",
            )
            shutil.copy(src, tmp)
            run(
                ["lean", "-DwarningAsError=true", "-o", module + ".olean", src.name],
                tmp,
                env,
                True,
            )
            run(["leanchecker", "--fresh", module], tmp, env, True)
            print(f"Lean 4.36.0 fresh kernel replay passed: {module}", flush=True)
        run(
            [
                sys.executable,
                str(HERE / "generate_figures.py"),
                "--out",
                str(tmp / "figures"),
            ],
            tmp,
            env,
        )
        for name in ("ising.pdf", "traces.pdf"):
            require(
                (tmp / "figures" / name).read_bytes()
                == (HERE / "figures" / name).read_bytes(),
                f"stale figure: {name}",
            )
        for name in ("main.tex", "references.bib"):
            shutil.copy(HERE / name, tmp)
        run(
            [
                "latexmk",
                "-pdf",
                "-halt-on-error",
                "-interaction=nonstopmode",
                "main.tex",
            ],
            tmp,
            env,
        )
        log = (tmp / "main.log").read_text()
        require(
            not re.search(
                r"Warning|Underfull|Overfull|undefined references|^!", log, re.M
            ),
            "LaTeX diagnostics",
        )
        require("Warning--" not in (tmp / "main.blg").read_text(), "BibTeX warnings")
        pages = int(
            re.search(r"Pages:\s+(\d+)", run(["pdfinfo", "main.pdf"], tmp, env)).group(
                1
            )
        )
        require(12 <= pages <= 14, "page count")
        require(
            (HERE / "main.pdf").read_bytes() == (tmp / "main.pdf").read_bytes(),
            "stale manuscript PDF",
        )
        print(
            f"Verified {pages} pages, both vector figures, every table cell and 241 Euler factors."
        )


if __name__ == "__main__":
    main()
