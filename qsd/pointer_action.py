# Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
# Licensed under the BSD 3-Clause License with Explicit Patent Reservation (no patent license granted); see ../LICENSE.

"""Epoch-II embodied pointer, action, circulation, saddle, and coarse-graining kernel.

Provides exact rational (`fractions.Fraction`) evaluators for the seven
Epoch-II operators of Quantitative Symbolic Dynamics (`cpl`, `comm`,
`transduce`, `flux`, `quad`, `saddle`, `cgr`), specified in
`docs/OPERATOR_ALGEBRA.md` and typed in `qsd/sorts.json`.

All arithmetic is exact over Q (`fractions.Fraction`). Floating-point inputs
are refused so no algebraic identity or regime boundary depends on rounding:

- `cpl`        Reader-writer coupling `K = R A^T = S + N`, exact channel-rank
               gate, rank-one Cauchy-Schwarz saddle, `GL_k` monoculture gauge
               twin vs. chimeric skew, and 3-node chiral ring Hopf instability
               gate (`k > 2a`).
- `comm`       Lie commutators `[A, B]`, group commutator holonomy, loop
               resolvent `(I - G)^-1`, labeled vs. pooled brackets, and
               order sensitivity of finite maps.
- `transduce`  Frame-safe consuming transitions `(S - Del) | Add` (`Del <= Pre`)
               under pre-paid resource-cone solvency `r - c >= 0` prior to gain `g`.
- `flux`       Symmetric edge traffic `(F + F^T)/2` vs. skew net current `F - F^T`,
               exact Kirchhoff-Hodge split into gradient and cycle parts, and
               zero-progress regime classification.
- `quad`       Midpoint-preserving pair homophily `Q = D^T H(M) D` over `Sym^2`.
- `saddle`     Exact minimax and alpha-beta on finite trees, zero-sum matrix
               value (von Neumann duality checked), observation-quotient maximin,
               meet-semilattice Borromean deadlock vs. guarded-OR rescue, and
               exact rational Todorov desirability superposition plus team defect.
- `cgr`        Commuting-square defect `Pi Phi - Phi' Pi`, exact bias/dispersion
               split, multi-stage renormalization defect telescoping, discrete
               lumpability and coarsest lumpable refinement, and the covariance
               clumping identity `E[x^T M x] - mu^T M mu = Tr(M Sigma)`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Callable, Iterable, Mapping, Sequence, Union

Matrix = tuple[tuple[Fraction, ...], ...]
Vector = tuple[Fraction, ...]


class PointerActionKernelError(ValueError):
    """Malformed, non-exact, or out-of-domain input. Fail loud."""


class TransductionError(PointerActionKernelError):
    """A transition is inapplicable: missing precondition or budget breach."""


class SingularMatrixError(PointerActionKernelError):
    """An inverse or unique solve was requested for a singular matrix."""


# ---------------------------------------------------------------------------
# Exact rational linear algebra
# ---------------------------------------------------------------------------


def q(value: object) -> Fraction:
    """Coerce an exact scalar to Fraction. Floats and bools are refused."""

    if isinstance(value, bool):
        raise PointerActionKernelError("bool is not an exact rational scalar")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        try:
            return Fraction(value)
        except (ValueError, ZeroDivisionError) as exc:
            raise PointerActionKernelError(f"bad rational literal {value!r}") from exc
    raise PointerActionKernelError(f"non-exact scalar {value!r} ({type(value).__name__})")


def vector(values: Iterable[object]) -> Vector:
    out = tuple(q(v) for v in values)
    if not out:
        raise PointerActionKernelError("empty vector")
    return out


def matrix(rows: Iterable[Iterable[object]]) -> Matrix:
    out = tuple(tuple(q(v) for v in row) for row in rows)
    if not out or not out[0]:
        raise PointerActionKernelError("empty matrix")
    width = len(out[0])
    if any(len(row) != width for row in out):
        raise PointerActionKernelError("ragged matrix")
    return out


def shape(a: Matrix) -> tuple[int, int]:
    am = matrix(a)
    return len(am), len(am[0])


def identity(n: int) -> Matrix:
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        raise PointerActionKernelError("identity size must be a positive integer")
    return tuple(tuple(Fraction(int(i == j)) for j in range(n)) for i in range(n))


def zeros(rows: int, cols: int) -> Matrix:
    if isinstance(rows, bool) or not isinstance(rows, int) or rows < 1:
        raise PointerActionKernelError("zeros row count must be a positive integer")
    if isinstance(cols, bool) or not isinstance(cols, int) or cols < 1:
        raise PointerActionKernelError("zeros column count must be a positive integer")
    return tuple(tuple(Fraction(0) for _ in range(cols)) for _ in range(rows))


def transpose(a: Matrix) -> Matrix:
    am = matrix(a)
    return tuple(zip(*am))


def matmul(a: Matrix, b: Matrix) -> Matrix:
    am, bm = matrix(a), matrix(b)
    if len(am[0]) != len(bm):
        raise PointerActionKernelError(f"matmul shape mismatch {(len(am), len(am[0]))} x {(len(bm), len(bm[0]))}")
    bt = tuple(zip(*bm))
    return tuple(tuple(sum((x * y for x, y in zip(row, col)), Fraction(0)) for col in bt) for row in am)


def madd(a: Matrix, b: Matrix) -> Matrix:
    am, bm = matrix(a), matrix(b)
    if (len(am), len(am[0])) != (len(bm), len(bm[0])):
        raise PointerActionKernelError("madd shape mismatch")
    return tuple(tuple(x + y for x, y in zip(ra, rb)) for ra, rb in zip(am, bm))


def msub(a: Matrix, b: Matrix) -> Matrix:
    am, bm = matrix(a), matrix(b)
    if (len(am), len(am[0])) != (len(bm), len(bm[0])):
        raise PointerActionKernelError("msub shape mismatch")
    return tuple(tuple(x - y for x, y in zip(ra, rb)) for ra, rb in zip(am, bm))


def mscale(c: object, a: Matrix) -> Matrix:
    cq = q(c)
    am = matrix(a)
    return tuple(tuple(cq * x for x in row) for row in am)


def is_zero(a: Matrix) -> bool:
    am = matrix(a)
    return all(x == 0 for row in am for x in row)


def frobenius_sq(a: Matrix) -> Fraction:
    am = matrix(a)
    return sum((x * x for row in am for x in row), Fraction(0))


def dot(u: Sequence[object], v: Sequence[object]) -> Fraction:
    uv, vv = vector(u), vector(v)
    if len(uv) != len(vv):
        raise PointerActionKernelError("dot length mismatch")
    return sum((x * y for x, y in zip(uv, vv)), Fraction(0))


def column(v: Sequence[object]) -> Matrix:
    vv = vector(v)
    return tuple((x,) for x in vv)


def _row_reduce(a: Matrix) -> tuple[list[list[Fraction]], list[int]]:
    rows = [list(r) for r in a]
    n_rows, n_cols = len(rows), len(rows[0])
    pivots: list[int] = []
    r = 0
    for c in range(n_cols):
        pivot = next((i for i in range(r, n_rows) if rows[i][c] != 0), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inv = 1 / rows[r][c]
        rows[r] = [x * inv for x in rows[r]]
        for i in range(n_rows):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        pivots.append(c)
        r += 1
        if r == n_rows:
            break
    return rows, pivots


def rank(a: Matrix) -> int:
    """Exact rank over Q by Gauss-Jordan elimination."""

    return len(_row_reduce(matrix(a))[1])


def det(a: Matrix) -> Fraction:
    a = matrix(a)
    n, m = shape(a)
    if n != m:
        raise PointerActionKernelError("det of a non-square matrix")
    rows = [list(r) for r in a]
    sign = Fraction(1)
    result = Fraction(1)
    for c in range(n):
        pivot = next((i for i in range(c, n) if rows[i][c] != 0), None)
        if pivot is None:
            return Fraction(0)
        if pivot != c:
            rows[c], rows[pivot] = rows[pivot], rows[c]
            sign = -sign
        result *= rows[c][c]
        for i in range(c + 1, n):
            f = rows[i][c] / rows[c][c]
            rows[i] = [x - f * y for x, y in zip(rows[i], rows[c])]
    return sign * result


def inverse(a: Matrix) -> Matrix:
    a = matrix(a)
    n, m = shape(a)
    if n != m:
        raise SingularMatrixError("inverse of a non-square matrix")
    aug = tuple(row + identity(n)[i] for i, row in enumerate(a))
    reduced, pivots = _row_reduce(aug)
    if pivots[:n] != list(range(n)):
        raise SingularMatrixError("matrix is singular over Q")
    return tuple(tuple(row[n:]) for row in reduced[:n])


def solve(a: Matrix, b: Sequence[Fraction]) -> Vector:
    """Unique solution of a square nonsingular system."""

    x = matmul(inverse(a), column(tuple(q(v) for v in b)))
    return tuple(row[0] for row in x)


def symmetric_part(k: Matrix) -> Matrix:
    km = matrix(k)
    if len(km) != len(km[0]):
        raise PointerActionKernelError("symmetric_part requires a square matrix")
    return mscale(Fraction(1, 2), madd(km, transpose(km)))


def skew_part(k: Matrix) -> Matrix:
    km = matrix(k)
    if len(km) != len(km[0]):
        raise PointerActionKernelError("skew_part requires a square matrix")
    return mscale(Fraction(1, 2), msub(km, transpose(km)))


# ---------------------------------------------------------------------------
# cpl: reader-writer coupling, rank gate, rank-one saddle, gauge twin
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CouplingVerdict:
    coupling: Matrix
    symmetric: Matrix
    skew: Matrix
    channel_bound: int
    rank: int
    relative_rank: int
    rank_feasible: bool


def sum_zero_basis(m: int) -> Matrix:
    """Columns e_i - e_m (i < m): a basis of the relative space 1-perp."""

    if isinstance(m, bool) or not isinstance(m, int) or m < 2:
        raise PointerActionKernelError("relative space needs at least two actors")
    return tuple(
        tuple(Fraction(1 if r == c else (-1 if r == m - 1 else 0)) for c in range(m - 1))
        for r in range(m)
    )


def mean_projector(m: int) -> Matrix:
    """P = I - (1/m) 1 1^T: orthogonal projector onto 1-perp."""

    if isinstance(m, bool) or not isinstance(m, int) or m < 1:
        raise PointerActionKernelError("mean_projector size must be a positive integer")
    return tuple(
        tuple(Fraction(int(i == j)) - Fraction(1, m) for j in range(m)) for i in range(m)
    )


def couple_pointers(readers: Matrix, writers: Matrix, channel_bound: int) -> CouplingVerdict:
    """K = R A^T with exact S/N split and the channel-rank gate rank(K) <= k.

    `relative_rank` is the rank of K acting on relative (translation-free)
    coordinates, P K B with B a basis of 1-perp (0 when m == 1).
    Declared channels C may exceed `channel_bound`: `rank_feasible` tests
    whether the realized operator K fits within `channel_bound` (`rank(K) <= k`).
    """

    r, a = matrix(readers), matrix(writers)
    if shape(r) != shape(a):
        raise PointerActionKernelError("readers and writers must share shape (m actors x C channels)")
    if isinstance(channel_bound, bool) or not isinstance(channel_bound, int) or channel_bound < 1:
        raise PointerActionKernelError("channel_bound must be a positive integer")
    m, _ = shape(r)
    k = matmul(r, transpose(a))
    rel_rk = rank(matmul(matmul(mean_projector(m), k), sum_zero_basis(m))) if m >= 2 else 0
    rk = rank(k)
    return CouplingVerdict(
        coupling=k,
        symmetric=symmetric_part(k),
        skew=skew_part(k),
        channel_bound=channel_bound,
        rank=rk,
        relative_rank=rel_rk,
        rank_feasible=rk <= channel_bound,
    )


def channel_menu_feasible(target_relative: Matrix, channel_bound: int) -> bool:
    """A target relative operator is realizable with k channels iff rank <= k."""

    if isinstance(channel_bound, bool) or not isinstance(channel_bound, int) or channel_bound < 1:
        raise PointerActionKernelError("channel_bound must be a positive integer")
    return rank(matrix(target_relative)) <= channel_bound


def bound_rotor(mu: object, omega: object) -> Matrix:
    """Relative 2x2 operator -mu I + omega J (radial binding mu, spin omega)."""

    m, w = q(mu), q(omega)
    return ((-m, -w), (w, -m))


@dataclass(frozen=True)
class RankOneSaddle:
    gram: Fraction
    det_symmetric_on_span: Fraction
    closed_form: Fraction
    is_saddle: bool


def rank_one_saddle(r: Sequence[object], a: Sequence[object]) -> RankOneSaddle:
    """For K = r a^T, the symmetric part restricted to span(r, a).

    det(S|span) is computed from the matrix S built out of K and the basis
    B = [r a] as det(B^T S B) / det(B^T B) when r and a are linearly
    independent, and equals 0 when r and a are collinear (gram == 0).
    It matches the closed form ((r.a)^2 - |r|^2 |a|^2) / 4 <= 0 and is
    strictly negative (`is_saddle = True`) iff r and a are linearly independent.
    """

    rv, av = vector(r), vector(a)
    if len(rv) != len(av):
        raise PointerActionKernelError("r and a must have equal length")
    closed = (dot(rv, av) ** 2 - dot(rv, rv) * dot(av, av)) / 4
    basis = transpose((rv, av))
    gram = det(matmul(transpose(basis), basis))
    if gram == 0:
        return RankOneSaddle(
            gram=Fraction(0),
            det_symmetric_on_span=Fraction(0),
            closed_form=closed,
            is_saddle=False,
        )
    k = matmul(column(rv), transpose(column(av)))
    s = symmetric_part(k)
    restricted = det(matmul(matmul(transpose(basis), s), basis)) / gram
    return RankOneSaddle(gram=gram, det_symmetric_on_span=restricted, closed_form=closed, is_saddle=restricted < 0)


@dataclass(frozen=True)
class GaugeTwinVerdict:
    coupling: Matrix
    symmetric: Matrix
    skew: Matrix
    monoculture_hold: bool
    chimera_skew: Fraction
    chimera_symmetric: Fraction
    chimera_moves: bool


def gauge_twin_chimera(r: Sequence[object], a: Sequence[object], gauge: Matrix) -> GaugeTwinVerdict:
    """Actor u = (r, a) and its gauge twin u~ = (G^T r, G^-1 a).

    With K_uv = r_u . a_v the twin population reproduces every monoculture
    coupling identically (K_u~u~ = K_uu for all G in GL_C(Q) and all r, a),
    while the mixed pair carries:
    - N_uu~ = r^T (G^-1 - G) a / 2 (vanishes for all (r, a) iff G = G^-1);
    - S_uu~ = r^T (G^-1 + G) a / 2 (equals K_uu AND N_uu~ = 0 for all (r, a)
      iff G = I_C).
    """

    rv, av, g = vector(r), vector(a), matrix(gauge)
    if shape(g) != (len(rv), len(rv)) or len(av) != len(rv):
        raise PointerActionKernelError("gauge must be C x C for C-channel pointers")
    g_inv = inverse(g)
    twin_r = tuple(row[0] for row in matmul(transpose(g), column(rv)))
    twin_a = tuple(row[0] for row in matmul(g_inv, column(av)))
    verdict = couple_pointers((rv, twin_r), (av, twin_a), channel_bound=len(rv))
    k = verdict.coupling
    return GaugeTwinVerdict(
        coupling=k,
        symmetric=verdict.symmetric,
        skew=verdict.skew,
        monoculture_hold=k[1][1] == k[0][0],
        chimera_skew=verdict.skew[0][1],
        chimera_symmetric=verdict.symmetric[0][1],
        chimera_moves=verdict.skew[0][1] != 0 or verdict.symmetric[0][1] != k[0][0],
    )


@dataclass(frozen=True)
class ChiralRingVerdict:
    jacobian: Matrix
    symmetric: Matrix
    skew: Matrix
    relative_jacobian: Matrix
    sync_eigenvalue: Fraction
    re_rotational: Fraction
    im_rotational_sq: Fraction
    char_poly_rel: tuple[Fraction, Fraction, Fraction]
    hopf_unstable: bool
    oscillatory: bool
    limit_cycle_radius_sq: Fraction | None
    limit_cycle_omega_sq: Fraction


def chiral_ring_instability(
    decay_a: object,
    coupling_k: object,
    *,
    cubic_b: object | None = None,
    symmetric_coupling: bool = False,
) -> ChiralRingVerdict:
    """Exact rational stability and Hopf rotation gate for a 3-node relaxer ring.

    Three overdamped scalar relaxers (`dx_i/dt = -a x_i`, `a > 0`) coupled in a
    directed cyclic inhibitory ring `J = -a I_3 - k C_3` (`k >= 0`) satisfy:
    - synchronous mode `1 = (1, 1, 1)^T`: eigenvalue `-a - k < 0` (always damped);
    - 2D relative subspace `1-perp`: characteristic polynomial over Q
      `(lambda + a - k/2)^2 + (3/4) k^2 = 0`, so `Re(lambda) = k/2 - a` and
      `Im(lambda)^2 = (3/4) k^2`.
    Hence `0 <= k < 2a` is asymptotically stable, while `k > 2a` triggers an
    endogenous 2D rotating instability (`hopf_unstable=True`; with cubic
    saturation `-b r^2 x_i`, `R*^2 = (k/2 - a)/b` and `omega*^2 = (3/4) k^2`
    over Q). Under mutual symmetric coupling `-a I_3 - (k/2)(C_3 + C_3^T)`,
    `skew == 0` and `Im(lambda)^2 == 0` (zero rotation at every `k`).
    """

    if not isinstance(symmetric_coupling, bool):
        raise PointerActionKernelError("symmetric_coupling must be a bool")
    a, k = q(decay_a), q(coupling_k)
    if a <= 0:
        raise PointerActionKernelError("isolated relaxer decay_a must be strictly positive")
    if k < 0:
        raise PointerActionKernelError("ring coupling_k must be non-negative")
    b = None if cubic_b is None else q(cubic_b)
    if b is not None and b <= 0:
        raise PointerActionKernelError("cubic saturation cubic_b must be strictly positive")

    c3: Matrix = (
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
    )
    if symmetric_coupling:
        ring = mscale(Fraction(1, 2), madd(c3, transpose(c3)))
    else:
        ring = c3
    j = msub(mscale(-a, identity(3)), mscale(k, ring))

    # Synchronous mode check on (1, 1, 1)^T:
    ones = column((Fraction(1), Fraction(1), Fraction(1)))
    sync_eig = -(a + k)
    if matmul(j, ones) != mscale(sync_eig, ones):
        raise PointerActionKernelError("synchronous mode check failed")

    # Exact restriction to 1-perp via sum_zero_basis(3) and its left inverse:
    b_rel = sum_zero_basis(3)
    b_pinv: Matrix = (
        (Fraction(2, 3), Fraction(-1, 3), Fraction(-1, 3)),
        (Fraction(-1, 3), Fraction(2, 3), Fraction(-1, 3)),
    )
    j_rel = matmul(matmul(b_pinv, j), b_rel)
    tr_rel = j_rel[0][0] + j_rel[1][1]
    det_rel = det(j_rel)
    re_rot = tr_rel / 2
    im_sq = det_rel - re_rot * re_rot
    if im_sq < 0:
        raise PointerActionKernelError("unexpected real-split discriminant on 3-node ring")

    expected_re = k / 2 - a
    expected_im_sq = Fraction(0) if symmetric_coupling else Fraction(3, 4) * k * k
    if re_rot != expected_re or im_sq != expected_im_sq:
        raise PointerActionKernelError("relative ring spectrum disagreed with exact algebraic form")

    oscillatory = im_sq > 0
    hopf_unstable = re_rot > 0 and oscillatory
    if b is None:
        r_sq = None
    elif hopf_unstable:
        r_sq = re_rot / b
    else:
        r_sq = Fraction(0)

    return ChiralRingVerdict(
        jacobian=j,
        symmetric=symmetric_part(j),
        skew=skew_part(j),
        relative_jacobian=j_rel,
        sync_eigenvalue=sync_eig,
        re_rotational=re_rot,
        im_rotational_sq=im_sq,
        char_poly_rel=(Fraction(1), -tr_rel, det_rel),
        hopf_unstable=hopf_unstable,
        oscillatory=oscillatory,
        limit_cycle_radius_sq=r_sq,
        limit_cycle_omega_sq=im_sq,
    )


# ---------------------------------------------------------------------------
# comm: labeled commutators, holonomy, loop resolvent, finite-map order
# ---------------------------------------------------------------------------


def commutator(a: Matrix, b: Matrix) -> Matrix:
    a, b = matrix(a), matrix(b)
    return msub(matmul(a, b), matmul(b, a))


def group_commutator(a: Matrix, b: Matrix) -> Matrix:
    """Holonomy of the loop a, b, a^-1, b^-1: A B A^-1 B^-1."""

    a, b = matrix(a), matrix(b)
    return matmul(matmul(matmul(a, b), inverse(a)), inverse(b))


def loop_resolvent(g: Matrix) -> Matrix:
    """(I - G)^-1, the exact sum over all loops when it exists."""

    g = matrix(g)
    return inverse(msub(identity(shape(g)[0]), g))


@dataclass(frozen=True)
class PoolingVerdict:
    labeled: dict[int, Matrix]
    pooled: Matrix
    labeled_nonzero: bool
    pooled_zero: bool


def pooled_versus_labeled(labeled_a: Sequence[Matrix], labeled_b: Sequence[Matrix]) -> PoolingVerdict:
    """Compare actor-matched brackets [A^c, B^c] with the bracket of the means."""

    if not labeled_a or not labeled_b:
        raise PointerActionKernelError("need at least one labeled operator on each side")
    if len(labeled_a) != len(labeled_b):
        raise PointerActionKernelError("labeled_a and labeled_b must have matching actor count")
    la = [matrix(x) for x in labeled_a]
    lb = [matrix(x) for x in labeled_b]
    base_shape = shape(la[0])
    if base_shape[0] != base_shape[1]:
        raise PointerActionKernelError("labeled operators must be square matrices")
    if any(shape(x) != base_shape for x in la) or any(shape(y) != base_shape for y in lb):
        raise PointerActionKernelError("all labeled operators must share matrix shape")
    mean_a = mscale(Fraction(1, len(la)), _msum(la))
    mean_b = mscale(Fraction(1, len(lb)), _msum(lb))
    brackets = {c: commutator(la[c], lb[c]) for c in range(len(la))}
    pooled = commutator(mean_a, mean_b)
    return PoolingVerdict(
        labeled=brackets,
        pooled=pooled,
        labeled_nonzero=any(not is_zero(v) for v in brackets.values()),
        pooled_zero=is_zero(pooled),
    )


def _msum(mats: Sequence[Matrix]) -> Matrix:
    total = mats[0]
    for m in mats[1:]:
        total = madd(total, m)
    return total


FiniteMap = tuple[int, ...]


def finite_map(images: Iterable[int], size: int | None = None) -> FiniteMap:
    out = tuple(images)
    n = len(out) if size is None else size
    if isinstance(n, bool) or not isinstance(n, int) or n < 0:
        raise PointerActionKernelError("finite map carrier size must be a non-negative integer")
    if len(out) != n or any(not isinstance(x, int) or isinstance(x, bool) or not 0 <= x < n for x in out):
        raise PointerActionKernelError("finite map must send range(n) into range(n)")
    return out


def compose_maps(f: FiniteMap, g: FiniteMap) -> FiniteMap:
    """(f o g)(x) = f(g(x)): apply g first."""

    fm, gm = finite_map(f), finite_map(g)
    if len(fm) != len(gm):
        raise PointerActionKernelError("finite maps on different carriers")
    return tuple(fm[gm[x]] for x in range(len(gm)))


def order_sensitive(f: FiniteMap, g: FiniteMap) -> bool:
    fm, gm = finite_map(f), finite_map(g)
    return compose_maps(fm, gm) != compose_maps(gm, fm)


# ---------------------------------------------------------------------------
# transduce: frame-safe consuming transitions under a resource cone
# ---------------------------------------------------------------------------


def _coerce_atom_set(atoms: Iterable[str], field_name: str = "state") -> frozenset[str]:
    if isinstance(atoms, (str, bytes)):
        raise PointerActionKernelError(f"{field_name} must be an iterable of atom strings, not a bare string")
    items = tuple(atoms)
    if any(not isinstance(x, str) or not x for x in items):
        raise PointerActionKernelError(f"{field_name} elements must be non-empty strings")
    return frozenset(items)


@dataclass(frozen=True)
class TransductionAction:
    name: str
    pre: frozenset[str]
    delete: frozenset[str]
    add: frozenset[str]
    cost: Vector
    gain: Vector

    def __post_init__(self) -> None:
        if not isinstance(self.name, str) or not self.name:
            raise PointerActionKernelError("action name must be a non-empty string")
        pre_s = _coerce_atom_set(self.pre, "pre")
        del_s = _coerce_atom_set(self.delete, "delete")
        add_s = _coerce_atom_set(self.add, "add")
        cost_v = vector(self.cost)
        gain_v = vector(self.gain)
        object.__setattr__(self, "pre", pre_s)
        object.__setattr__(self, "delete", del_s)
        object.__setattr__(self, "add", add_s)
        object.__setattr__(self, "cost", cost_v)
        object.__setattr__(self, "gain", gain_v)
        if not self.delete <= self.pre:
            raise PointerActionKernelError(
                f"{self.name}: frame safety requires delete <= pre (only consume what is required present)"
            )
        if self.delete & self.add:
            raise PointerActionKernelError(f"{self.name}: delete and add must be disjoint")
        if len(self.cost) != len(self.gain):
            raise PointerActionKernelError(f"{self.name}: cost and gain dimensions differ")
        if any(x < 0 for x in self.cost) or any(x < 0 for x in self.gain):
            raise PointerActionKernelError(f"{self.name}: cost and gain must be non-negative")


def action(
    name: str,
    pre: Iterable[str] = (),
    delete: Iterable[str] = (),
    add: Iterable[str] = (),
    cost: Iterable[object] = (0,),
    gain: Iterable[object] = (0,),
) -> TransductionAction:
    return TransductionAction(
        name=name,
        pre=_coerce_atom_set(pre, "pre"),
        delete=_coerce_atom_set(delete, "delete"),
        add=_coerce_atom_set(add, "add"),
        cost=vector(cost),
        gain=vector(gain),
    )


ResourceState = tuple[frozenset[str], Vector]


def applicable(state: Iterable[str], resources: Iterable[object], act: TransductionAction) -> bool:
    if not isinstance(act, TransductionAction):
        raise PointerActionKernelError("act must be a TransductionAction")
    s = _coerce_atom_set(state, "state")
    r = vector(resources)
    if any(x < 0 for x in r):
        raise PointerActionKernelError("resource state must lie in the non-negative cone")
    if len(r) != len(act.cost):
        raise PointerActionKernelError("resource dimension mismatch")
    return act.pre <= s and all(rv - cv >= 0 for rv, cv in zip(r, act.cost))


def transduce(state: Iterable[str], resources: Iterable[object], act: TransductionAction) -> ResourceState:
    """(S - Del) | Add with r' = r - c + g. Paying is checked before gaining."""

    if not isinstance(act, TransductionAction):
        raise PointerActionKernelError("act must be a TransductionAction")
    s = _coerce_atom_set(state, "state")
    r = vector(resources)
    if any(x < 0 for x in r):
        raise PointerActionKernelError("resource state must lie in the non-negative cone")
    if len(r) != len(act.cost):
        raise PointerActionKernelError("resource dimension mismatch")
    if not act.pre <= s:
        raise TransductionError(f"{act.name}: missing preconditions {sorted(act.pre - s)}")
    if not applicable(s, r, act):
        raise TransductionError(f"{act.name}: budget breach, cost {act.cost} exceeds resources {r}")
    return (s - act.delete) | act.add, tuple(x - c + g for x, c, g in zip(r, act.cost, act.gain))


def run_plan(
    state: Iterable[str], resources: Iterable[object], plan: Sequence[TransductionAction]
) -> tuple[ResourceState, ...]:
    """Execute a plan, returning every intermediate state. Fails at the first breach."""

    s0 = _coerce_atom_set(state, "state")
    r0 = vector(resources)
    if any(x < 0 for x in r0):
        raise PointerActionKernelError("resource state must lie in the non-negative cone")
    current: ResourceState = (s0, r0)
    trace = [current]
    for act in plan:
        current = transduce(current[0], current[1], act)
        trace.append(current)
    return tuple(trace)


def net_effect(act: TransductionAction, weights: Iterable[object]) -> Fraction:
    """w . (gain - cost). A weighting is conserved by the action iff this is 0."""

    w = vector(weights)
    if len(w) != len(act.cost):
        raise PointerActionKernelError("weight dimension mismatch")
    return dot(w, tuple(g - c for g, c in zip(act.gain, act.cost)))


# ---------------------------------------------------------------------------
# flux: traffic / net current, exact Hodge split, regime classifier
# ---------------------------------------------------------------------------

REGIME_REST = "rest"
REGIME_PRODUCTIVE = "productive"
REGIME_REGRESSIVE = "regressive"
REGIME_RECIPROCAL_CHURN = "reciprocal_churn"
REGIME_UNPRODUCTIVE_TRANSPORT = "unproductive_transport"
REGIME_CYCLIC_LIVELOCK = "cyclic_livelock"


@dataclass(frozen=True)
class PathCurrentVerdict:
    vertices: tuple[str, ...]
    edges: tuple[tuple[str, str], ...]
    traffic: dict[tuple[str, str], Fraction]
    current: dict[tuple[str, str], Fraction]
    divergence: dict[str, Fraction]
    gradient_part: dict[tuple[str, str], Fraction]
    cycle_part: dict[tuple[str, str], Fraction]
    regime: str


def _has_positive_current_cycle(verts: Sequence[str], current: Mapping[tuple[str, str], Fraction]) -> bool:
    """True iff the directed graph of strictly positive skew currents J^+ contains a cycle."""

    adj: dict[str, list[str]] = {v: [] for v in verts}
    indeg: dict[str, int] = {v: 0 for v in verts}
    for (u, v), k in current.items():
        if k > 0:
            adj[u].append(v)
            indeg[v] += 1
        elif k < 0:
            adj[v].append(u)
            indeg[u] += 1
    queue = [v for v in verts if indeg[v] == 0]
    visited = 0
    while queue:
        cur = queue.pop()
        visited += 1
        for nxt in adj[cur]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                queue.append(nxt)
    return visited < len(verts)


def decompose_path_current(
    vertices: Sequence[str],
    flows: Mapping[tuple[str, str], object],
    progress: object = 0,
) -> PathCurrentVerdict:
    """Split directed transition counts F into traffic and net current.

    Zero-count flow entries are stripped from graph support so padding with
    zero transitions never alters the Laplacian, Hodge components, or regime.
    For each active undirected edge {u, v} (oriented by vertex order) the
    traffic is (F_uv + F_vu) / 2 > 0 and the net current is K_uv = F_uv - F_vu.
    The current is split orthogonally over Q into a gradient part B^T phi and a
    divergence-free cycle part.

    Regimes at zero progress: a directed cycle in strictly positive net current
    J^+ is a cyclic livelock; acyclic nonzero net current J^+ is unproductive
    transport; zero net current with positive traffic is reciprocal churn.
    """

    verts = tuple(vertices)
    if len(set(verts)) != len(verts) or not verts:
        raise PointerActionKernelError("vertices must be distinct and non-empty")
    index = {v: i for i, v in enumerate(verts)}
    f: dict[tuple[str, str], Fraction] = {}
    for (u, v), count in flows.items():
        if u not in index or v not in index:
            raise PointerActionKernelError(f"flow ({u!r}, {v!r}) names an unknown vertex")
        if u == v:
            raise PointerActionKernelError("self-loops carry no current; drop them")
        c = q(count)
        if c < 0:
            raise PointerActionKernelError("transition counts must be non-negative")
        if c > 0:
            f[(u, v)] = f.get((u, v), Fraction(0)) + c
    edges = tuple(
        sorted(
            {(u, v) if index[u] < index[v] else (v, u) for (u, v) in f},
            key=lambda e: (index[e[0]], index[e[1]]),
        )
    )
    traffic = {e: (f.get(e, Fraction(0)) + f.get((e[1], e[0]), Fraction(0))) / 2 for e in edges}
    current = {e: f.get(e, Fraction(0)) - f.get((e[1], e[0]), Fraction(0)) for e in edges}
    divergence = {v: Fraction(0) for v in verts}
    for (u, v), k in current.items():
        divergence[u] += k
        divergence[v] -= k

    phi = {v: Fraction(0) for v in verts}
    for component in _components(verts, edges):
        if len(component) < 2:
            continue
        ground, free = component[0], component[1:]
        pos = {v: i for i, v in enumerate(free)}
        lap = [[Fraction(0)] * len(free) for _ in free]
        for (u, v) in edges:
            if u not in component and v not in component:
                continue
            for x, y in ((u, v), (v, u)):
                if x in pos:
                    lap[pos[x]][pos[x]] += 1
                    if y in pos:
                        lap[pos[x]][pos[y]] -= 1
        rhs = tuple(divergence[v] for v in free)
        sol = solve(tuple(tuple(row) for row in lap), rhs)
        for v, val in zip(free, sol):
            phi[v] = val
        phi[ground] = Fraction(0)
    gradient = {(u, v): phi[u] - phi[v] for (u, v) in edges}
    cycle = {e: current[e] - gradient[e] for e in edges}

    p = q(progress)
    total_traffic = sum(traffic.values(), Fraction(0))
    if total_traffic == 0:
        regime = REGIME_REST
    elif p > 0:
        regime = REGIME_PRODUCTIVE
    elif p < 0:
        regime = REGIME_REGRESSIVE
    elif _has_positive_current_cycle(verts, current):
        regime = REGIME_CYCLIC_LIVELOCK
    elif any(x != 0 for x in current.values()):
        regime = REGIME_UNPRODUCTIVE_TRANSPORT
    else:
        regime = REGIME_RECIPROCAL_CHURN
    return PathCurrentVerdict(
        vertices=verts,
        edges=edges,
        traffic=traffic,
        current=current,
        divergence=divergence,
        gradient_part=gradient,
        cycle_part=cycle,
        regime=regime,
    )


def _components(verts: Sequence[str], edges: Sequence[tuple[str, str]]) -> list[list[str]]:
    adj: dict[str, set[str]] = {v: set() for v in verts}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    seen: set[str] = set()
    comps: list[list[str]] = []
    for v in verts:
        if v in seen:
            continue
        stack, comp = [v], []
        seen.add(v)
        while stack:
            x = stack.pop()
            comp.append(x)
            for y in sorted(adj[x], key=verts.index):
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        comps.append(sorted(comp, key=verts.index))
    return comps


def circulation(verdict: PathCurrentVerdict, cycle: Sequence[str]) -> Fraction:
    """Sum of the net current along a closed simple vertex cycle of length >= 3."""

    cyc = tuple(cycle)
    if len(cyc) < 3 or len(set(cyc)) != len(cyc):
        raise PointerActionKernelError("circulation requires a simple cycle of at least three distinct vertices")
    vert_set = set(verdict.vertices)
    if any(v not in vert_set for v in cyc):
        raise PointerActionKernelError("circulation cycle references unknown vertex")
    total = Fraction(0)
    for u, v in zip(cyc, cyc[1:] + (cyc[0],)):
        if (u, v) in verdict.current:
            total += verdict.current[(u, v)]
        elif (v, u) in verdict.current:
            total -= verdict.current[(v, u)]
        else:
            raise PointerActionKernelError(f"cycle edge ({u!r}, {v!r}) carries no recorded flow")
    return total


# ---------------------------------------------------------------------------
# quad: pair homophily and Sym^2 coordinates
# ---------------------------------------------------------------------------

HessianLike = Union[Matrix, Callable[[Vector], Matrix]]


def sym2_coordinates(d: Sequence[object]) -> Vector:
    """Weighted upper-triangular Sym^2 lift of D (diagonal D_i^2, off-diagonal 2 D_i D_j).

    Satisfies exact inner-product duality `<vech(H), sym2(D)> == D^T H D` for all
    symmetric `H == H^T` across `binom(n + 1, 2)` coordinates.
    """

    dv = vector(d)
    return tuple(
        dv[i] * dv[j] if i == j else Fraction(2) * dv[i] * dv[j]
        for i in range(len(dv))
        for j in range(i, len(dv))
    )


def vech(h: Matrix) -> Vector:
    """Upper-triangular half-vectorization `H_{ij}` (`i <= j`) of a symmetric matrix `H`."""

    hm = matrix(h)
    n, m = shape(hm)
    if n != m or hm != transpose(hm):
        raise PointerActionKernelError("vech requires a symmetric square matrix (H == H^T)")
    return tuple(hm[i][j] for i in range(n) for j in range(i, n))


@dataclass(frozen=True)
class HomophilyVerdict:
    mean: Vector
    difference: Vector
    energy: Fraction
    sym2: Vector


def homophily_energy(x_i: Sequence[object], x_j: Sequence[object], hessian: HessianLike) -> HomophilyVerdict:
    """Q = D^T H(M) D == <vech(H(M)), sym2(D)> with M = (x_i + x_j) / 2 and D = x_i - x_j."""

    xi, xj = vector(x_i), vector(x_j)
    if len(xi) != len(xj):
        raise PointerActionKernelError("pair members must share dimension")
    m = tuple((a + b) / 2 for a, b in zip(xi, xj))
    d = tuple(a - b for a, b in zip(xi, xj))
    h = matrix(hessian(m) if callable(hessian) else hessian)
    if shape(h) != (len(d), len(d)):
        raise PointerActionKernelError("hessian must be d x d")
    if h != transpose(h):
        raise PointerActionKernelError("hessian must be symmetric (H == H^T)")
    energy = matmul(matmul(transpose(column(d)), h), column(d))[0][0]
    sym2 = sym2_coordinates(d)
    if dot(vech(h), sym2) != energy:
        raise PointerActionKernelError("Sym^2 inner-product duality defect")
    return HomophilyVerdict(mean=m, difference=d, energy=energy, sym2=sym2)


def population_pair_energy(
    positions: Sequence[Sequence[object]],
    hessian: HessianLike,
    pairs: Iterable[tuple[int, int]] | None = None,
) -> Fraction:
    """Sum of Q over the given pairs (default: all unordered pairs)."""

    pts = [vector(p) for p in positions]
    if pts:
        dim = len(pts[0])
        if any(len(p) != dim for p in pts):
            raise PointerActionKernelError("positions must share dimension")
    if pairs is None:
        chosen_list = list(combinations(range(len(pts)), 2))
    else:
        chosen_list = []
        for pair in pairs:
            if not isinstance(pair, Sequence) or len(pair) != 2:
                raise PointerActionKernelError("each pair must be a 2-index sequence")
            i, j = pair[0], pair[1]
            if (
                isinstance(i, bool)
                or isinstance(j, bool)
                or not isinstance(i, int)
                or not isinstance(j, int)
                or not (0 <= i < len(pts))
                or not (0 <= j < len(pts))
            ):
                raise PointerActionKernelError("pair indices must be non-negative integers in range(len(positions))")
            chosen_list.append((i, j))
    return sum((homophily_energy(pts[i], pts[j], hessian).energy for i, j in chosen_list), Fraction(0))


def first_moment(positions: Sequence[Sequence[object]]) -> Vector:
    pts = [vector(p) for p in positions]
    if not pts:
        raise PointerActionKernelError("empty population")
    dim = len(pts[0])
    if any(len(p) != dim for p in pts):
        raise PointerActionKernelError("positions must share dimension")
    return tuple(sum(col, Fraction(0)) / len(pts) for col in zip(*pts))


# ---------------------------------------------------------------------------
# saddle: minimax, alpha-beta, matrix games, observation quotients,
#         coalition obstructions
# ---------------------------------------------------------------------------

GameNode = Union[Fraction, int, str, tuple]
MAX = "max"
MIN = "min"


def _children(node: tuple) -> tuple[tuple[str, GameNode], ...]:
    if len(node) != 2 or node[0] not in (MAX, MIN) or not node[1]:
        raise PointerActionKernelError("internal node must be ('max'|'min', ((action, child), ...))")
    return tuple(node[1])


def minimax(node: GameNode) -> Fraction:
    if not isinstance(node, tuple):
        return q(node)
    values = [minimax(child) for _, child in _children(node)]
    return max(values) if node[0] == MAX else min(values)


def alphabeta(node: GameNode) -> tuple[Fraction, int]:
    """Alpha-beta value and the number of leaves evaluated."""

    leaves = [0]

    def rec(n: GameNode, alpha: Fraction | None, beta: Fraction | None) -> Fraction:
        if not isinstance(n, tuple):
            leaves[0] += 1
            return q(n)
        if n[0] == MAX:
            best: Fraction | None = None
            for _, child in _children(n):
                v = rec(child, alpha, beta)
                best = v if best is None or v > best else best
                alpha = best if alpha is None or best > alpha else alpha
                if beta is not None and alpha >= beta:
                    break
            return best  # type: ignore[return-value]
        best = None
        for _, child in _children(n):
            v = rec(child, alpha, beta)
            best = v if best is None or v < best else best
            beta = best if beta is None or best < beta else beta
            if alpha is not None and alpha >= beta:
                break
        return best  # type: ignore[return-value]

    value = rec(node, None, None)
    return value, leaves[0]


def principal_variation(node: GameNode) -> tuple[str, ...]:
    path: list[str] = []
    while isinstance(node, tuple):
        target = minimax(node)
        for act, child in _children(node):
            if minimax(child) == target:
                path.append(act)
                node = child
                break
    return tuple(path)


@dataclass(frozen=True)
class MatrixGameVerdict:
    value: Fraction
    row_strategy: Vector
    column_strategy: Vector


def _maximin_vertex(payoff: Matrix) -> tuple[Fraction, Vector]:
    """max_x min_j x^T M e_j over the simplex, by exact vertex enumeration."""

    m, n = shape(payoff)
    # unknowns: x_0..x_{m-1}, v. Inequalities: x_i >= 0 (m), x^T M_j - v >= 0 (n).
    ineq: list[tuple[Fraction, ...]] = []
    for i in range(m):
        ineq.append(tuple(Fraction(int(t == i)) for t in range(m)) + (Fraction(0),))
    for j in range(n):
        ineq.append(tuple(payoff[i][j] for i in range(m)) + (Fraction(-1),))
    simplex_row = tuple(Fraction(1) for _ in range(m)) + (Fraction(0),)
    best: tuple[Fraction, Vector] | None = None
    for tight in combinations(range(len(ineq)), m):
        system = (simplex_row,) + tuple(ineq[t] for t in tight)
        try:
            sol = solve(system, (Fraction(1),) + tuple(Fraction(0) for _ in tight))
        except SingularMatrixError:
            continue
        x, v = sol[:m], sol[m]
        if any(xi < 0 for xi in x):
            continue
        if any(dot(x, tuple(payoff[i][j] for i in range(m))) < v for j in range(n)):
            continue
        if best is None or v > best[0]:
            best = (v, x)
    if best is None:
        raise PointerActionKernelError("no feasible vertex found (malformed payoff matrix)")
    return best


def zero_sum_matrix_value(payoff: Matrix) -> MatrixGameVerdict:
    """Exact value and optimal mixed strategies of a finite zero-sum game.

    The row player's maximin and the column player's minimax are computed
    separately; their equality (von Neumann) is checked, not assumed.
    """

    mtx = matrix(payoff)
    v_row, x = _maximin_vertex(mtx)
    neg_t = mscale(-1, transpose(mtx))
    v_col_neg, y = _maximin_vertex(neg_t)
    if v_row != -v_col_neg:
        raise PointerActionKernelError("maximin and minimax disagree: solver defect")
    return MatrixGameVerdict(value=v_row, row_strategy=x, column_strategy=y)


def observation_maximin(
    states: Sequence[str],
    actions: Sequence[str],
    payoff: Mapping[tuple[str, str], object],
    observation: Mapping[str, str],
    *,
    mixed: bool = False,
) -> Fraction:
    """Adversary picks the state; the actor sees only observation(state).

    Strategies must be measurable with respect to the observation quotient:
    - `mixed=False` (default): pure measurable strategies `max_{a in A} min_{s in C} M(s, a)`
      per observation class `C`, minimized across classes.
    - `mixed=True`: exact rational behavioral simplex strategies `max_{x in Delta(A)} min_{s in C} x^T M_C e_s`
      per observation class `C`, minimized across classes.
    The identity quotient is perfect information.
    """

    if not isinstance(mixed, bool):
        raise PointerActionKernelError("mixed must be a bool")
    st_tuple = tuple(states)
    act_tuple = tuple(actions)
    if not st_tuple or not act_tuple:
        raise PointerActionKernelError("states and actions must be non-empty")
    if len(set(st_tuple)) != len(st_tuple) or len(set(act_tuple)) != len(act_tuple):
        raise PointerActionKernelError("states and actions must be distinct")
    classes: dict[str, list[str]] = {}
    for s in st_tuple:
        if s not in observation:
            raise PointerActionKernelError(f"state {s!r} has no observation")
        classes.setdefault(observation[s], []).append(s)
    pay: dict[tuple[str, str], Fraction] = {}
    for s in st_tuple:
        for a in act_tuple:
            if (s, a) not in payoff:
                raise PointerActionKernelError(f"missing payoff entry {(s, a)!r}")
            pay[(s, a)] = q(payoff[(s, a)])
    per_class: list[Fraction] = []
    for members in classes.values():
        if mixed:
            class_mtx = tuple(
                tuple(pay[(s, a)] for s in members)
                for a in act_tuple
            )
            per_class.append(_maximin_vertex(class_mtx)[0])
        else:
            per_class.append(max(min(pay[(s, a)] for s in members) for a in act_tuple))
    return min(per_class)


def bilinear_game_field_split(payoff: Matrix) -> tuple[Matrix, Matrix]:
    """Jacobian of the simultaneous ascent field of the game x^T M y.

    The field is (M y, -M^T x); its Jacobian [[0, M], [-M^T, 0]] is purely
    skew, so the symmetric (potential) part is zero and the dynamics rotate.
    """

    mtx = matrix(payoff)
    m, n = shape(mtx)
    top = tuple(tuple(Fraction(0) for _ in range(m)) + row for row in mtx)
    neg_mt = mscale(-1, transpose(mtx))
    bottom = tuple(row + tuple(Fraction(0) for _ in range(n)) for row in neg_mt)
    jac = top + bottom
    return symmetric_part(jac), skew_part(jac)


def _validate_nonneg_int_masks(masks: Iterable[int], *, full: int | None = None) -> tuple[int, ...]:
    out = tuple(masks)
    for m in out:
        if isinstance(m, bool) or not isinstance(m, int) or m < 0:
            raise PointerActionKernelError("competence/write bitmasks must be non-negative integers")
        if full is not None and (m & ~full) != 0:
            raise PointerActionKernelError("bitmask exceeds universe_bits")
    return out


def meet(masks: Iterable[int]) -> int:
    ms = _validate_nonneg_int_masks(masks)
    if not ms:
        raise PointerActionKernelError("meet requires at least one bitmask")
    out = ms[0]
    for m in ms[1:]:
        out &= m
    return out


def borromean_trios(masks: Sequence[int]) -> tuple[tuple[int, int, int], ...]:
    """Index trios whose pairwise meets are nonzero but whose triple meet is zero."""

    ms = _validate_nonneg_int_masks(masks)
    found = []
    for a, b, c in combinations(range(len(ms)), 3):
        ma, mb, mc = ms[a], ms[b], ms[c]
        if ma & mb and ma & mc and mb & mc and not (ma & mb & mc):
            found.append((a, b, c))
    return tuple(found)


def minimal_deadlock_order(masks: Sequence[int]) -> int | None:
    """Smallest coalition size whose meet is zero (None if no coalition deadlocks)."""

    ms = _validate_nonneg_int_masks(masks)
    for size in range(1, len(ms) + 1):
        if any(meet(ms[i] for i in combo) == 0 for combo in combinations(range(len(ms)), size)):
            return size
    return None


@dataclass(frozen=True)
class OrRescueVerdict:
    covers: bool
    leaks: tuple[tuple[int, int], ...]
    rescued: bool
    incompetent_writes: tuple[int, ...] = ()
    unprotected_self_writes: tuple[int, ...] = ()


def guarded_or_rescue(
    masks: Sequence[int], writes: Sequence[int], protected: Sequence[int], universe_bits: int
) -> OrRescueVerdict:
    """Four-clause territory-guarded OR rescue over a `universe_bits` bit universe.

    Enforces all four soundness and coverage clauses:
    1. `incompetent_writes`: actors `a` writing outside their competence (`writes[a] & ~masks[a] != 0`);
    2. `unprotected_self_writes`: actors `a` writing outside their declared territory (`writes[a] & ~protected[a] != 0`);
    3. `leaks`: ordered pairs `(a, b)` (`a != b`) where `writes[a] & protected[b] != 0`;
    4. `covers`: active competent guarded union `OR_a (writes[a] & protected[a] & masks[a]) == 2^B - 1`.
    """

    if isinstance(universe_bits, bool) or not isinstance(universe_bits, int) or universe_bits < 1:
        raise PointerActionKernelError("universe_bits must be a positive integer")
    full = (1 << universe_bits) - 1
    ms = _validate_nonneg_int_masks(masks, full=full)
    ws = _validate_nonneg_int_masks(writes, full=full)
    ps = _validate_nonneg_int_masks(protected, full=full)
    if not (len(ms) == len(ws) == len(ps)):
        raise PointerActionKernelError("masks, writes, and protected must align")

    k = len(ms)
    incompetent = tuple(a for a in range(k) if (ws[a] & (~ms[a] & full)) != 0)
    unprotected_self = tuple(a for a in range(k) if (ws[a] & (~ps[a] & full)) != 0)
    leaks = tuple(
        (a, b) for a in range(k) for b in range(k) if a != b and (ws[a] & ps[b]) != 0
    )
    active_union = 0
    for a in range(k):
        active_union |= ws[a] & ps[a] & ms[a]
    covers = active_union == full
    rescued = bool(covers and not leaks and not incompetent and not unprotected_self)
    return OrRescueVerdict(
        covers=covers,
        leaks=leaks,
        rescued=rescued,
        incompetent_writes=incompetent,
        unprotected_self_writes=unprotected_self,
    )


@dataclass(frozen=True)
class DesirabilityVerdict:
    desirability_i: Vector
    desirability_b: Vector
    bellman_residual: Vector
    policy_ii: Matrix
    policy_ib: Matrix


def _validate_absorbing_markov(
    p_ii: Matrix, p_ib: Matrix, gamma_i: Sequence[object] | object
) -> tuple[Matrix, Matrix, Vector]:
    pii, pib = matrix(p_ii), matrix(p_ib)
    n_i, n_i_cols = shape(pii)
    n_ib_rows, _ = shape(pib)
    if n_i != n_i_cols or n_ib_rows != n_i:
        raise PointerActionKernelError("p_ii must be n_I x n_I and p_ib must be n_I x n_B")
    for x in range(n_i):
        if any(v < 0 for v in pii[x]) or any(v < 0 for v in pib[x]):
            raise PointerActionKernelError("transition probabilities must be non-negative")
        row_sum = sum(pii[x], Fraction(0)) + sum(pib[x], Fraction(0))
        if row_sum != 1:
            raise PointerActionKernelError(f"interior row {x} sums to {row_sum}, expected 1")
    if isinstance(gamma_i, (int, Fraction, str)) and not isinstance(gamma_i, bool):
        gam = (q(gamma_i),) * n_i
    elif isinstance(gamma_i, Sequence):
        gam = vector(gamma_i)
    else:
        raise PointerActionKernelError("gamma_i must be a rational scalar or sequence")
    if len(gam) != n_i or any(g < 0 or g > 1 for g in gam):
        raise PointerActionKernelError("gamma_i entries must lie in [0, 1] with length n_I")
    return pii, pib, gam


def _desirability_operator_and_rhs(
    pii: Matrix, pib: Matrix, gam: Vector, zb: Vector
) -> tuple[Matrix, Vector]:
    n_i = len(gam)
    gamma_p_ii = tuple(tuple(gam[x] * pii[x][y] for y in range(n_i)) for x in range(n_i))
    op = msub(identity(n_i), gamma_p_ii)
    rhs = tuple(
        gam[x] * sum((pib[x][b] * zb[b] for b in range(len(zb))), Fraction(0))
        for x in range(n_i)
    )
    return op, rhs


def _solve_spectral_desirability_system(op: Matrix, rhs: Vector) -> Vector:
    """Solve `(I - Gamma_I P_II) z_I = rhs`, verifying M-matrix spectral solvability."""

    op_inv = inverse(op)
    if any(val < 0 for row in op_inv for val in row):
        raise PointerActionKernelError("spectral radius of Gamma_I P_II is >= 1; desirability resolvent diverges")
    sol_col = matmul(op_inv, column(rhs))
    return tuple(row[0] for row in sol_col)


def _controlled_policy_from_desirability(
    pii: Matrix,
    pib: Matrix,
    zi: Vector,
    zb: Vector,
    *,
    allow_zero_denom: bool = False,
) -> tuple[Matrix, Matrix, tuple[bool, ...]]:
    n_i = len(zi)
    n_b = len(zb)
    pol_ii = []
    pol_ib = []
    pos_mask: list[bool] = []
    for x in range(n_i):
        denom = sum((pii[x][y] * zi[y] for y in range(n_i)), Fraction(0)) + sum(
            (pib[x][b] * zb[b] for b in range(n_b)), Fraction(0)
        )
        if denom <= 0:
            if not allow_zero_denom:
                raise PointerActionKernelError(
                    f"interior state {x} has zero reachable desirability; policy undefined"
                )
            pol_ii.append(tuple(Fraction(0) for _ in range(n_i)))
            pol_ib.append(tuple(Fraction(0) for _ in range(n_b)))
            pos_mask.append(False)
        else:
            pol_ii.append(tuple(pii[x][y] * zi[y] / denom for y in range(n_i)))
            pol_ib.append(tuple(pib[x][b] * zb[b] / denom for b in range(n_b)))
            pos_mask.append(True)
    return tuple(pol_ii), tuple(pol_ib), tuple(pos_mask)


def solve_desirability(
    p_ii: Matrix,
    p_ib: Matrix,
    gamma_i: Sequence[object] | object,
    z_b: Sequence[object],
) -> DesirabilityVerdict:
    """Exact rational Todorov desirability resolvent (I - Gamma_I P_II) z_I = Gamma_I P_IB z_B.

    All computations remain over Q (`Fraction`) with zero `exp` or `log` calls;
    the optimal controlled Markov kernel is `u*(y|x) = P(y|x) z(y) / sum_w P(w|x) z(w)`.
    """

    pii, pib, gam = _validate_absorbing_markov(p_ii, p_ib, gamma_i)
    zb = vector(z_b)
    if len(zb) != shape(pib)[1] or any(v < 0 for v in zb):
        raise PointerActionKernelError("z_b must be non-negative with length n_B")
    op, rhs = _desirability_operator_and_rhs(pii, pib, gam, zb)
    zi = _solve_spectral_desirability_system(op, rhs)
    residual = tuple(
        sum((op[x][y] * zi[y] for y in range(len(zi))), Fraction(0)) - rhs[x]
        for x in range(len(zi))
    )
    if any(r != 0 for r in residual):
        raise PointerActionKernelError("desirability linear solve left nonzero Bellman residual")
    pol_ii, pol_ib, _ = _controlled_policy_from_desirability(pii, pib, zi, zb, allow_zero_denom=False)
    return DesirabilityVerdict(
        desirability_i=zi,
        desirability_b=zb,
        bellman_residual=residual,
        policy_ii=pol_ii,
        policy_ib=pol_ib,
    )


@dataclass(frozen=True)
class DesirabilityCompositionVerdict:
    weights: Vector
    component_verdicts: tuple[DesirabilityVerdict, ...]
    composed_z_i: Vector
    composed_z_b: Vector
    bellman_residual: Vector
    optimal_policy_ii: Matrix
    optimal_policy_ib: Matrix
    naive_blend_policy_ii: Matrix
    naive_blend_policy_ib: Matrix
    policy_differs_from_naive_blend: bool


def compose_desirability(
    p_ii: Matrix,
    p_ib: Matrix,
    gamma_i: Sequence[object] | object,
    weights: Sequence[object],
    boundary_tasks: Sequence[Sequence[object]],
) -> DesirabilityCompositionVerdict:
    """Compose boundary tasks via exact linear superposition z = sum_r w_r z^(r) over Q.

    Individual tasks solve `(I - Gamma_I P_II) z_I^(r) = Gamma_I P_IB z_B^(r)`
    without failing if an individual task leaves an interior state with zero
    reachable desirability; per-task policies are populated where positive, and
    the optimal controlled policy `u*` is constructed on the combined `z`.
    """

    pii, pib, gam = _validate_absorbing_markov(p_ii, p_ib, gamma_i)
    w = vector(weights)
    if not boundary_tasks or len(w) != len(boundary_tasks):
        raise PointerActionKernelError("weights and boundary_tasks must be non-empty and aligned")
    if any(wk < 0 for wk in w) or sum(w, Fraction(0)) == 0:
        raise PointerActionKernelError("weights must be non-negative and not all zero")

    n_i = shape(pii)[0]
    n_b = shape(pib)[1]
    comps_list: list[DesirabilityVerdict] = []
    pos_masks: list[tuple[bool, ...]] = []
    for task in boundary_tasks:
        zb_r = vector(task)
        if len(zb_r) != n_b or any(v < 0 for v in zb_r):
            raise PointerActionKernelError("each boundary task z_b must be non-negative with length n_B")
        op_r, rhs_r = _desirability_operator_and_rhs(pii, pib, gam, zb_r)
        zi_r = _solve_spectral_desirability_system(op_r, rhs_r)
        res_r = tuple(
            sum((op_r[x][y] * zi_r[y] for y in range(n_i)), Fraction(0)) - rhs_r[x]
            for x in range(n_i)
        )
        if any(rv != 0 for rv in res_r):
            raise PointerActionKernelError("component desirability solve left nonzero Bellman residual")
        pol_ii_r, pol_ib_r, pmask_r = _controlled_policy_from_desirability(
            pii, pib, zi_r, zb_r, allow_zero_denom=True
        )
        comps_list.append(
            DesirabilityVerdict(
                desirability_i=zi_r,
                desirability_b=zb_r,
                bellman_residual=res_r,
                policy_ii=pol_ii_r,
                policy_ib=pol_ib_r,
            )
        )
        pos_masks.append(pmask_r)

    comps = tuple(comps_list)
    comp_zi = tuple(
        sum((w[r] * comps[r].desirability_i[x] for r in range(len(w))), Fraction(0))
        for x in range(n_i)
    )
    comp_zb = tuple(
        sum((w[r] * comps[r].desirability_b[b] for r in range(len(w))), Fraction(0))
        for b in range(n_b)
    )
    op, rhs = _desirability_operator_and_rhs(pii, pib, gam, comp_zb)
    residual = tuple(
        sum((op[x][y] * comp_zi[y] for y in range(n_i)), Fraction(0)) - rhs[x]
        for x in range(n_i)
    )
    if any(r != 0 for r in residual):
        raise PointerActionKernelError("linear desirability superposition failed Bellman check")

    opt_ii, opt_ib, _ = _controlled_policy_from_desirability(
        pii, pib, comp_zi, comp_zb, allow_zero_denom=False
    )
    naive_ii_rows: list[tuple[Fraction, ...]] = []
    naive_ib_rows: list[tuple[Fraction, ...]] = []
    for x in range(n_i):
        active_w = sum((w[r] for r in range(len(w)) if pos_masks[r][x]), Fraction(0))
        if active_w <= 0:
            raise PointerActionKernelError(f"interior state {x} has zero weighted reachable desirability")
        naive_ii_rows.append(
            tuple(
                sum((w[r] * comps[r].policy_ii[x][y] for r in range(len(w)) if pos_masks[r][x]), Fraction(0))
                / active_w
                for y in range(n_i)
            )
        )
        naive_ib_rows.append(
            tuple(
                sum((w[r] * comps[r].policy_ib[x][b] for r in range(len(w)) if pos_masks[r][x]), Fraction(0))
                / active_w
                for b in range(n_b)
            )
        )
    naive_ii = tuple(naive_ii_rows)
    naive_ib = tuple(naive_ib_rows)
    differs = opt_ii != naive_ii or opt_ib != naive_ib
    return DesirabilityCompositionVerdict(
        weights=w,
        component_verdicts=comps,
        composed_z_i=comp_zi,
        composed_z_b=comp_zb,
        bellman_residual=residual,
        optimal_policy_ii=opt_ii,
        optimal_policy_ib=opt_ib,
        naive_blend_policy_ii=naive_ii,
        naive_blend_policy_ib=naive_ib,
        policy_differs_from_naive_blend=differs,
    )


def corridor_desirability_witness(
    length: int = 7,
    gamma: object = Fraction(4, 5),
    weights: Sequence[object] = (1, 1),
) -> tuple[DesirabilityCompositionVerdict, tuple[Fraction, ...]]:
    """1D symmetric random-walk corridor `{0..length-1}` with absorbing ends `{0, length-1}`.

    Returns `(verdict, right_step_probabilities)` across interior states `1..length-2`.
    At `length=7, gamma=4/5, weights=(1, 1)`, `u*(right | 1) = 4/17`,
    `u*(right | 3) = 1/2`, and `u*(right | 5) = 13/17`.
    """

    if isinstance(length, bool) or not isinstance(length, int) or length < 3:
        raise PointerActionKernelError("corridor length must be an integer >= 3")
    n_i = length - 2
    half = Fraction(1, 2)
    pii = tuple(
        tuple(half if abs(x - y) == 1 else Fraction(0) for y in range(n_i))
        for x in range(n_i)
    )
    pib = tuple(
        (half if x == 0 else Fraction(0), half if x == n_i - 1 else Fraction(0))
        for x in range(n_i)
    )
    verdict = compose_desirability(pii, pib, gamma, weights, ((1, 0), (0, 1)))
    right_probs = tuple(
        verdict.optimal_policy_ii[x][x + 1] if x < n_i - 1 else verdict.optimal_policy_ib[x][1]
        for x in range(n_i)
    )
    return verdict, right_probs


@dataclass(frozen=True)
class TeamDesirabilityDefect:
    bellman_defect: Vector
    defect_l2_sq: Fraction
    true_coupled_z_i: Vector
    desirability_shift: Vector
    superposition_broken: bool


def team_coupling_bellman_defect(
    p_ii_coupled: Matrix,
    p_ib_coupled: Matrix,
    gamma_i: Sequence[object] | object,
    composed_z_i: Sequence[object],
    composed_z_b: Sequence[object],
    *,
    coupling_pair: tuple[Matrix, Matrix] | None = None,
) -> TeamDesirabilityDefect:
    """Bellman residual incurred when a second agent perturbs P -> P^(b).

    Evaluates `(I - Gamma_I P_II^(b)) z_I - Gamma_I P_IB^(b) z_B` over Q and
    compares `z_I` against the exact re-solved team desirability `z_I^(b)`.
    When `coupling_pair=(reader, writer)` is supplied, adds the bilinear
    cross-agent coupling `couple_pointers(reader, writer).coupling`
    onto `p_ii_coupled` prior to Markov kernel validation.
    """

    if coupling_pair is not None:
        if not isinstance(coupling_pair, Sequence) or len(coupling_pair) != 2:
            raise PointerActionKernelError("coupling_pair must be a (reader, writer) matrix pair")
        r_mat, a_mat = matrix(coupling_pair[0]), matrix(coupling_pair[1])
        ch_bound = max(shape(r_mat)[1], 1)
        cpl_delta = couple_pointers(r_mat, a_mat, channel_bound=ch_bound).coupling
        p_ii_coupled = madd(matrix(p_ii_coupled), cpl_delta)
    pii_b, pib_b, gam = _validate_absorbing_markov(p_ii_coupled, p_ib_coupled, gamma_i)
    zi = vector(composed_z_i)
    zb = vector(composed_z_b)
    if len(zi) != shape(pii_b)[0] or len(zb) != shape(pib_b)[1]:
        raise PointerActionKernelError("composed desirability vectors do not match coupled transition shapes")
    op_b, rhs_b = _desirability_operator_and_rhs(pii_b, pib_b, gam, zb)
    defect = tuple(
        sum((op_b[x][y] * zi[y] for y in range(len(zi))), Fraction(0)) - rhs_b[x]
        for x in range(len(zi))
    )
    l2_sq = dot(defect, defect)
    true_zb = _solve_spectral_desirability_system(op_b, rhs_b)
    shift = tuple(zi[x] - true_zb[x] for x in range(len(zi)))
    return TeamDesirabilityDefect(
        bellman_defect=defect,
        defect_l2_sq=l2_sq,
        true_coupled_z_i=true_zb,
        desirability_shift=shift,
        superposition_broken=l2_sq != 0,
    )


# ---------------------------------------------------------------------------
# cgr: commuting-square defect, Moore-Penrose Pythagorean split, Krylov
#      coarse-graining completion, lumpability, clumping covariance
# ---------------------------------------------------------------------------


def moore_penrose_right_section(pi: Matrix) -> Matrix:
    """Exact rational right Moore-Penrose pseudoinverse `Lambda = Pi^T (Pi Pi^T)^-1`.

    Requires `Pi` (`m x n`) to have full row rank `m` over `Q`. Guarantees both
    `Pi Lambda = I_m` and `Pi (I_n - Lambda Pi)^T = 0`.
    """

    pim = matrix(pi)
    m, _ = shape(pim)
    if rank(pim) != m:
        raise SingularMatrixError("projection Pi does not have full row rank over Q")
    pi_t = transpose(pim)
    return matmul(pi_t, inverse(matmul(pim, pi_t)))


def commuting_square_defect(pi: Matrix, phi_micro: Matrix, phi_macro: Matrix) -> Matrix:
    pi, phi_micro, phi_macro = matrix(pi), matrix(phi_micro), matrix(phi_macro)
    return msub(matmul(pi, phi_micro), matmul(phi_macro, pi))


@dataclass(frozen=True)
class DefectDecomposition:
    defect: Matrix
    bias: Matrix
    dispersion: Matrix
    induced_macro: Matrix
    lumpable: bool
    orthogonal_section: bool = False
    pythagorean_holds: bool = False


def defect_decomposition(pi: Matrix, section: Matrix, phi_micro: Matrix, phi_macro: Matrix) -> DefectDecomposition:
    """Split Pi Phi - Phi' Pi into a macro-law bias and an intra-fibre dispersion.

    With Pi Lambda = I: bias = (Pi Phi Lambda - Phi') Pi (the right factor Pi
    is kept, since Pi Pi^T need not be I) and dispersion = Pi Phi (I - Lambda Pi).
    Whenever `Lambda = Pi^T (Pi Pi^T)^-1` (`orthogonal_section = True`),
    `||defect||_F^2 == ||bias||_F^2 + ||dispersion||_F^2` holds identically over `Q`.
    """

    pi, lam = matrix(pi), matrix(section)
    phi_micro, phi_macro = matrix(phi_micro), matrix(phi_macro)
    rows, cols = shape(pi)
    if shape(lam) != (cols, rows):
        raise PointerActionKernelError("section must have transpose shape of pi")
    if shape(phi_micro) != (cols, cols) or shape(phi_macro) != (rows, rows):
        raise PointerActionKernelError("phi_micro and phi_macro must be square on micro and macro spaces")
    if matmul(pi, lam) != identity(rows):
        raise PointerActionKernelError("section must satisfy Pi Lambda = I")
    d = commuting_square_defect(pi, phi_micro, phi_macro)
    induced = matmul(matmul(pi, phi_micro), lam)
    bias = matmul(msub(induced, phi_macro), pi)
    proj_ker = msub(identity(cols), matmul(lam, pi))
    dispersion = matmul(matmul(pi, phi_micro), proj_ker)
    if madd(bias, dispersion) != d:
        raise PointerActionKernelError("bias + dispersion != defect: decomposition defect")
    orth = is_zero(matmul(pi, transpose(proj_ker)))
    pyth = frobenius_sq(d) == frobenius_sq(bias) + frobenius_sq(dispersion)
    if orth and not pyth:
        raise PointerActionKernelError("Moore-Penrose Pythagorean Frobenius identity failed")
    return DefectDecomposition(
        defect=d,
        bias=bias,
        dispersion=dispersion,
        induced_macro=induced,
        lumpable=is_zero(dispersion),
        orthogonal_section=orth,
        pythagorean_holds=pyth,
    )


@dataclass(frozen=True)
class KrylovCompletionVerdict:
    lifted_projection: Matrix
    lifted_section: Matrix
    induced_macro: Matrix
    decomposition: DefectDecomposition
    added_rows: int


def complete_lumpable_projection(pi: Matrix, phi_micro: Matrix) -> KrylovCompletionVerdict:
    """Complete a full-row-rank projection `Pi` into a `Phi`-invariant Krylov surjection over `Q`.

    Iteratively adjoins linearly independent intra-fibre leakage rows of
    `Pi_k Phi (I - Lambda_k Pi_k)` (using the exact rational Moore-Penrose right
    section `Lambda_k = Pi_k^T (Pi_k Pi_k^T)^-1`) until dispersion vanishes
    identically (`Pi_hat Phi == Phi_hat' Pi_hat`).
    """

    pim = matrix(pi)
    phim = matrix(phi_micro)
    m, n = shape(pim)
    if shape(phim) != (n, n):
        raise PointerActionKernelError("phi_micro must be n x n matching columns of pi")
    if rank(pim) != m:
        raise PointerActionKernelError("pi must have full row rank over Q")

    cand_rows = list(pim)
    cur_rank = m
    eye_n = identity(n)
    while cur_rank < n:
        pi_cur = tuple(cand_rows)
        lam_cur = moore_penrose_right_section(pi_cur)
        proj_ker = msub(eye_n, matmul(lam_cur, pi_cur))
        leak = matmul(matmul(pi_cur, phim), proj_ker)
        added = False
        for row in leak:
            trial = tuple(cand_rows + [row])
            r_new = rank(trial)
            if r_new > cur_rank:
                cand_rows.append(row)
                cur_rank = r_new
                added = True
                if cur_rank == n:
                    break
        if not added:
            break

    pi_hat = tuple(cand_rows)
    lam_hat = moore_penrose_right_section(pi_hat)
    induced_hat = matmul(matmul(pi_hat, phim), lam_hat)
    decomp_hat = defect_decomposition(pi_hat, lam_hat, phim, induced_hat)
    if not decomp_hat.lumpable or not is_zero(decomp_hat.defect):
        raise PointerActionKernelError("Krylov coarse-graining completion failed to eliminate dispersion")
    return KrylovCompletionVerdict(
        lifted_projection=pi_hat,
        lifted_section=lam_hat,
        induced_macro=induced_hat,
        decomposition=decomp_hat,
        added_rows=len(pi_hat) - m,
    )


@dataclass(frozen=True)
class MultiscaleTelescopeVerdict:
    composite_projection: Matrix
    composite_defect: Matrix
    stage_defects: tuple[Matrix, ...]
    telescoped_terms: tuple[Matrix, ...]
    stage_frob_sq: tuple[Fraction, ...]
    composite_frob_sq: Fraction
    stage_decompositions: tuple[DefectDecomposition, ...] | None
    composite_decomposition: DefectDecomposition | None


def multiscale_defect_telescope(
    projections: Sequence[Matrix],
    dynamics: Sequence[Matrix],
    sections: Sequence[Matrix] | None = None,
) -> MultiscaleTelescopeVerdict:
    """Exact m-stage coarse-graining defect telescoping across scales 0 -> 1 -> ... -> m.

    For 2 stages (`0 -> 1 -> 2`), `D_{0->2} = Pi_{1->2} D_{0->1} + D_{1->2} Pi_{0->1}`;
    in general, `D_{0->m} = sum_{s=0}^{m-1} Pi_{s+1->m} D_{s->s+1} Pi_{0->s}`,
    valid over Q for arbitrary non-orthonormal projections (`Pi Pi^T != I`).
    """

    if not projections:
        raise PointerActionKernelError("need at least one coarse-graining stage")
    pis = tuple(matrix(p) for p in projections)
    phis = tuple(matrix(f) for f in dynamics)
    m = len(pis)
    if len(phis) != m + 1:
        raise PointerActionKernelError("dynamics must have len(projections) + 1 matrices")
    for s, phi in enumerate(phis):
        r, c = shape(phi)
        if r != c:
            raise PointerActionKernelError(f"dynamics[{s}] must be square")
    for s, pi in enumerate(pis):
        out_dim, in_dim = shape(pi)
        if in_dim != shape(phis[s])[0] or out_dim != shape(phis[s + 1])[0]:
            raise PointerActionKernelError(
                f"projection[{s}] shape {shape(pi)} incompatible with scales {shape(phis[s])[0]} -> {shape(phis[s + 1])[0]}"
            )

    # Prefix products Pi_{0->s} and suffix products Pi_{s->m}:
    prefix: list[Matrix] = [identity(shape(phis[0])[0])]
    for s in range(m):
        prefix.append(matmul(pis[s], prefix[-1]))
    suffix: list[Matrix] = [identity(shape(phis[m])[0])]
    for s in range(m - 1, -1, -1):
        suffix.append(matmul(suffix[-1], pis[s]))
    suffix.reverse()

    comp_pi = prefix[m]
    comp_defect = commuting_square_defect(comp_pi, phis[0], phis[m])
    stage_defs = tuple(commuting_square_defect(pis[s], phis[s], phis[s + 1]) for s in range(m))
    terms = tuple(matmul(matmul(suffix[s + 1], stage_defs[s]), prefix[s]) for s in range(m))
    telescoped_sum = _msum(terms)
    if telescoped_sum != comp_defect:
        raise PointerActionKernelError("multiscale defect telescope disagreed with direct composite defect")

    stage_decomps: tuple[DefectDecomposition, ...] | None = None
    comp_decomp: DefectDecomposition | None = None
    if sections is not None:
        if len(sections) != m:
            raise PointerActionKernelError("sections must align with projections")
        lams = tuple(matrix(sec) for sec in sections)
        stage_decomps = tuple(
            defect_decomposition(pis[s], lams[s], phis[s], phis[s + 1]) for s in range(m)
        )
        comp_lam = lams[0]
        for s in range(1, m):
            comp_lam = matmul(comp_lam, lams[s])
        comp_decomp = defect_decomposition(comp_pi, comp_lam, phis[0], phis[m])

    return MultiscaleTelescopeVerdict(
        composite_projection=comp_pi,
        composite_defect=comp_defect,
        stage_defects=stage_defs,
        telescoped_terms=terms,
        stage_frob_sq=tuple(frobenius_sq(d) for d in stage_defs),
        composite_frob_sq=frobenius_sq(comp_defect),
        stage_decompositions=stage_decomps,
        composite_decomposition=comp_decomp,
    )


def lumpable_partition(phi: FiniteMap, labels: Sequence[object]) -> bool:
    """A finite map is lumpable through a labelling iff label(phi(x)) is constant on label fibres."""

    fm = finite_map(phi)
    if len(labels) != len(fm):
        raise PointerActionKernelError("labels must cover the carrier")
    image_label: dict[object, object] = {}
    for x, lab in enumerate(labels):
        target = labels[fm[x]]
        if image_label.setdefault(lab, target) != target:
            return False
    return True


def coarsest_lumpable_refinement(phi: FiniteMap, labels: Sequence[object]) -> tuple[int, ...]:
    """Iterate the meet with label o phi until stable; returns canonical block ids."""

    fm = finite_map(phi)
    if len(labels) != len(fm):
        raise PointerActionKernelError("labels must cover the carrier")
    current = _canonical(labels)
    while True:
        refined = _canonical(tuple((current[x], current[fm[x]]) for x in range(len(fm))))
        if refined == current:
            return current
        current = refined


def _canonical(labels: Sequence[object]) -> tuple[int, ...]:
    ids: dict[object, int] = {}
    return tuple(ids.setdefault(lab, len(ids)) for lab in labels)


@dataclass(frozen=True)
class ClumpingVerdict:
    mean_of_quadratic: Fraction
    quadratic_of_mean: Fraction
    trace_m_sigma: Fraction


def clumping_covariance(positions: Sequence[Sequence[object]], metric: Matrix) -> ClumpingVerdict:
    """E[x^T M x] - mu^T M mu equals Tr(M Sigma) with the population covariance.

    Both sides are computed independently and compared, so a mean-field macro
    law that drops Sigma is off by exactly this term.
    """

    pts = [vector(p) for p in positions]
    mtx = matrix(metric)
    n = len(pts)
    if n == 0:
        raise PointerActionKernelError("empty population")
    mu = first_moment(pts)
    d = len(mu)
    if shape(mtx) != (d, d):
        raise PointerActionKernelError("metric must be d x d matching position dimension")
    m_sym = symmetric_part(mtx)
    zero_d = tuple(Fraction(0) for _ in range(d))
    mean_quad = sum((homophily_energy(p, zero_d, m_sym).energy for p in pts), Fraction(0)) / n
    quad_mean = homophily_energy(mu, zero_d, m_sym).energy
    sigma = tuple(
        tuple(sum(((p[i] - mu[i]) * (p[j] - mu[j]) for p in pts), Fraction(0)) / n for j in range(d))
        for i in range(d)
    )
    trace = sum((matmul(mtx, sigma)[i][i] for i in range(d)), Fraction(0))
    if mean_quad - quad_mean != trace:
        raise PointerActionKernelError("clumping identity failed: arithmetic defect")
    return ClumpingVerdict(mean_of_quadratic=mean_quad, quadratic_of_mean=quad_mean, trace_m_sigma=trace)


# ---------------------------------------------------------------------------
# 8. Quantitative epsilon-Stability Over Q: l_inf Norms, Approximate Lumpability,
#    & Certified Perturbation Margins
# ---------------------------------------------------------------------------


def op_norm_inf(a: Matrix) -> Fraction:
    """Exact rational `l_inf` matrix operator norm `max_i sum_j |A_{i, j}|`."""

    mtx = matrix(a)
    if not mtx:
        return Fraction(0)
    return max(sum((abs(entry) for entry in row), Fraction(0)) for row in mtx)


def _mat_pow(a: Matrix, power: int) -> Matrix:
    if isinstance(power, bool) or not isinstance(power, int) or power < 0:
        raise PointerActionKernelError("matrix power must be a non-negative integer")
    mtx = matrix(a)
    r, c = shape(mtx)
    if r != c:
        raise PointerActionKernelError("matrix power requires a square matrix")
    acc = identity(r)
    for _ in range(power):
        acc = matmul(acc, mtx)
    return acc


@dataclass(frozen=True)
class ApproximateLumpabilityVerdict:
    """Quantitative `T`-step coarse-graining error bound over exact rationals `Q`."""

    single_step_defect_inf: Fraction
    phi_norm_inf: Fraction
    macro_norm_inf: Fraction
    horizon: int
    exact_horizon_defect_inf: Fraction
    telescoped_upper_bound: Fraction
    non_expansive: bool
    linear_bound: Fraction | None
    bound_holds: bool


def approximate_lumpability_horizon_bound(
    pi: Matrix,
    phi: Matrix,
    phi_macro: Matrix,
    horizon: int,
) -> ApproximateLumpabilityVerdict:
    """Compute exact `T`-step coarse-graining defect `||Pi Phi^T - (Phi')^T Pi||_inf` and
    verify its telescoped rational bound `eps * sum_{t=0}^{T-1} ||Phi'||_inf^t ||Phi||_inf^{T-1-t}`
    (reducing to the linear bound `T * eps` whenever `||Phi||_inf <= 1` and `||Phi'||_inf <= 1`)."""

    if isinstance(horizon, bool) or not isinstance(horizon, int) or horizon < 0:
        raise PointerActionKernelError("horizon must be a non-negative integer")
    pi_m = matrix(pi)
    phi_m = matrix(phi)
    macro_m = matrix(phi_macro)
    d1 = commuting_square_defect(pi_m, phi_m, macro_m)
    eps = op_norm_inf(d1)
    n_phi = op_norm_inf(phi_m)
    n_macro = op_norm_inf(macro_m)

    phi_t = _mat_pow(phi_m, horizon)
    macro_t = _mat_pow(macro_m, horizon)
    d_t = msub(matmul(pi_m, phi_t), matmul(macro_t, pi_m))
    exact_inf = op_norm_inf(d_t)

    tele_bound = sum(
        (eps * (n_macro**t) * (n_phi ** (horizon - 1 - t)) for t in range(horizon)),
        Fraction(0),
    )
    non_exp = bool(n_phi <= 1 and n_macro <= 1)
    lin_bound = Fraction(horizon) * eps if non_exp else None
    holds = bool(exact_inf <= tele_bound and (lin_bound is None or exact_inf <= lin_bound))
    return ApproximateLumpabilityVerdict(
        single_step_defect_inf=eps,
        phi_norm_inf=n_phi,
        macro_norm_inf=n_macro,
        horizon=horizon,
        exact_horizon_defect_inf=exact_inf,
        telescoped_upper_bound=tele_bound,
        non_expansive=non_exp,
        linear_bound=lin_bound,
        bound_holds=holds,
    )


@dataclass(frozen=True)
class PerturbationMarginVerdict:
    """Exact rational perturbation-ball stability margins for `transduce` cone solvency
    and `cpl` chimeric unmasking."""

    cone_min_margin: Fraction
    cone_perturbation_radius: Fraction
    cone_margin_certified: bool
    signal_magnitude: Fraction
    signal_noise_radius: Fraction
    signal_sign_certified: bool


def certify_perturbation_margin(
    resources: Sequence[object],
    cost: Sequence[object],
    cone_perturbation_radius: object,
    chimera_signal: object,
    signal_noise_radius: object,
) -> PerturbationMarginVerdict:
    """Certify whether pre-paid cone solvency `r - c >= eta` survives `|dr| + |dc| <= radius`
    and whether chimeric coupling/skew `|s| > eps` preserves strict sign across `|delta| <= eps`."""

    r_vec = vector(resources)
    c_vec = vector(cost)
    if len(r_vec) == 0 or len(r_vec) != len(c_vec):
        raise PointerActionKernelError("resources and cost must be non-empty vectors of equal length")
    rad_c = q(cone_perturbation_radius)
    sig = q(chimera_signal)
    rad_s = q(signal_noise_radius)
    if rad_c < 0 or rad_s < 0:
        raise PointerActionKernelError("perturbation radii must be non-negative")

    min_margin = min(rj - cj for rj, cj in zip(r_vec, c_vec))
    cone_ok = bool(min_margin >= rad_c)
    sig_mag = abs(sig)
    sig_ok = bool(sig_mag > rad_s)
    return PerturbationMarginVerdict(
        cone_min_margin=min_margin,
        cone_perturbation_radius=rad_c,
        cone_margin_certified=cone_ok,
        signal_magnitude=sig_mag,
        signal_noise_radius=rad_s,
        signal_sign_certified=sig_ok,
    )
