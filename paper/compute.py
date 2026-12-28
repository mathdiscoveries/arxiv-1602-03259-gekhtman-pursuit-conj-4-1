"""Hermetic computation and numerical diagnostics for Gekhtman Conjecture 4.1.

Verifies exact integer sign-margin proofs for the invariant phase strip
[5 pi / 4, 17 pi / 12], reproduces the 171-sample Dirichlet Green's operator
geodesic BVP velocity error table across N in {16, 40, 100} and x in
{0.04, 0.03, 0.02} (the x = 0.02 column in 30-digit decimal arithmetic,
since double precision leaves only roundoff there), integrates a 3-revolution numerical reduced pursuit trajectory (backward
Euler in y on the discretized BVP; z is not integrated), and
runs mutated-input negative controls. Zero external input files and zero
third-party dependencies.
"""

# Standard Library
from decimal import Decimal, localcontext
from fractions import Fraction
from math import asin, cos, exp, hypot, pi, sin, sqrt

# First Party
from ouropen_emit import Emitter

STRIP_A = 5.0 * pi / 4.0
STRIP_B = 17.0 * pi / 12.0
PHASE_STEPS = 19
# Digits of the decimal evaluation of the x = 0.02 column; the check
# bvp_x02_decimal_digits_suffice recomputes one row at DEC_DIGITS + 10.
DEC_DIGITS = 30


def warp_delta_and_grad(x: float, y: float) -> tuple[float, float, float]:
    """Return (a - 1, d_x a, d_y a) on the active strip 0 < x < 1/2."""
    exp_val = exp(-1.0 / x)
    phase = y - 1.0 / x
    delta = exp_val * (1.0 + 0.8 * sin(phase))
    gx_val = exp_val * (1.0 + 0.8 * (sin(phase) + cos(phase))) / (x * x)
    gy_val = 0.8 * exp_val * cos(phase)
    return delta, gx_val, gy_val


def solve_fiber_bvp(
    x: float,
    phase: float,
    h: float,
    cells: int = 256,
    iters: int = 6,
) -> tuple[float, float, float, float]:
    """Approximate the minimizing fiber geodesic segment via Green's operator.

    Uses the cancellation-free perturbation delta = a - 1 so
    1 / a^2 = 1 - (2 delta + delta^2) / (1 + delta)^2 retains full accuracy
    even when exp(-1 / x) << 1e-16. Returns (vx, vy, length, max_base_disp)
    where (vx, vy) is the base component of the unit initial tangent vector.
    """
    y = phase + 1.0 / x
    dx = [0.0] * cells
    dy = [0.0] * cells
    momentum = h
    vx = 0.0
    vy = 0.0
    for _ in range(iters):
        vals = [
            warp_delta_and_grad(x + dx[j], y + dy[j]) for j in range(cells)
        ]
        inv_a2_shift = sum(
            (2.0 * d + d * d) / ((1.0 + d) * (1.0 + d)) for d, _, _ in vals
        ) / cells
        momentum = h / (1.0 - inv_a2_shift)
        m2 = momentum * momentum
        ax = [m2 * gx / ((1.0 + d) ** 3) for d, gx, _ in vals]
        ay = [m2 * gy / ((1.0 + d) ** 3) for d, _, gy in vals]

        def integrate(acc: list[float]) -> tuple[float, list[float]]:
            first = (
                -sum((cells - j - 0.5) * acc[j] for j in range(cells))
                / (cells * cells)
            )
            vel = first
            pos = 0.0
            mid = []
            inv_n = 1.0 / cells
            half_inv_n = 0.5 * inv_n
            inv_2n2 = 0.5 * inv_n * inv_n
            inv_8n2 = 0.125 * inv_n * inv_n
            for val in acc:
                mid.append(pos + vel * half_inv_n + val * inv_8n2)
                pos += vel * inv_n + val * inv_2n2
                vel += val * inv_n
            return first, mid

        vx, dx = integrate(ax)
        vy, dy = integrate(ay)

    d0 = warp_delta_and_grad(x, y)[0]
    vz = h / (1.0 + d0 - inv_a2_shift - inv_a2_shift * d0)
    speed = hypot(vx, vy, vz)
    max_disp = max(hypot(dx[j], dy[j]) for j in range(cells))
    return vx / speed, vy / speed, speed, max_disp


def dec_sin_cos(t: Decimal) -> tuple[Decimal, Decimal]:
    """Taylor series for (sin t, cos t) at the context precision, |t| < 5."""
    if not abs(t) < 5:
        raise ValueError(f'dec_sin_cos expects |t| < 5, got {t}')
    with localcontext() as ctx:
        ctx.prec += 5
        tiny = Decimal(10) ** -ctx.prec
        t2 = t * t
        sin_val = term = t
        k = 1
        while abs(term) > tiny:
            term = -term * t2 / ((k + 1) * (k + 2))
            sin_val += term
            k += 2
        cos_val = term = Decimal(1)
        k = 0
        while abs(term) > tiny:
            term = -term * t2 / ((k + 1) * (k + 2))
            cos_val += term
            k += 2
    return +sin_val, +cos_val


def dec_warp(x: Decimal, y: Decimal) -> tuple[Decimal, Decimal, Decimal]:
    """Decimal twin of warp_delta_and_grad (amplitude exactly 4/5)."""
    exp_val = (-1 / x).exp()
    sin_val, cos_val = dec_sin_cos(y - 1 / x)
    amp = Decimal('0.8')
    delta = exp_val * (1 + amp * sin_val)
    gx_val = exp_val * (1 + amp * (sin_val + cos_val)) / (x * x)
    gy_val = amp * exp_val * cos_val
    return delta, gx_val, gy_val


def dec_fiber_residual(
    x: float,
    phase: float,
    h: float,
    cells: int = 256,
    iters: int = 6,
) -> Decimal:
    """Scaled residual |V + (h/2) grad a| / ((h/2) e^{-1/x}) in Decimal.

    The same discretisation as solve_fiber_bvp, step for step, at the same
    double inputs (converted exactly), evaluated at the context precision.
    In double precision the two terms of V + (h/2) grad a cancel to roundoff
    once x <= 0.02, and that roundoff differs between Python versions.
    """
    x_d, phase_d, h_d = Decimal(x), Decimal(phase), Decimal(h)
    y = phase_d + 1 / x_d
    dx = [Decimal(0)] * cells
    dy = [Decimal(0)] * cells
    vx = vy = inv_a2_shift = Decimal(0)
    for _ in range(iters):
        vals = [dec_warp(x_d + dx[j], y + dy[j]) for j in range(cells)]
        inv_a2_shift = sum(
            (2 * d + d * d) / ((1 + d) * (1 + d)) for d, _, _ in vals
        ) / cells
        momentum = h_d / (1 - inv_a2_shift)
        m2 = momentum * momentum
        ax = [m2 * gx / (1 + d) ** 3 for d, gx, _ in vals]
        ay = [m2 * gy / (1 + d) ** 3 for d, _, gy in vals]

        def integrate(acc: list[Decimal]) -> tuple[Decimal, list[Decimal]]:
            first = -sum(
                (cells - j - Decimal('0.5')) * acc[j] for j in range(cells)
            ) / (cells * cells)
            vel = first
            pos = Decimal(0)
            mid = []
            inv_n = Decimal(1) / cells
            for val in acc:
                mid.append(pos + vel * inv_n / 2 + val * inv_n * inv_n / 8)
                pos += vel * inv_n + val * inv_n * inv_n / 2
                vel += val * inv_n
            return first, mid

        vx, dx = integrate(ax)
        vy, dy = integrate(ay)

    d0, gx0, gy0 = dec_warp(x_d, y)
    vz = h_d / (1 + d0 - inv_a2_shift - inv_a2_shift * d0)
    speed = (vx * vx + vy * vy + vz * vz).sqrt()
    half_h = h_d / 2
    res = ((vx / speed + half_h * gx0) ** 2
           + (vy / speed + half_h * gy0) ** 2).sqrt()
    return res / (half_h * (-1 / x_d).exp())


def dec_max_residual(x: float, n_val: int, digits: int = DEC_DIGITS) -> float:
    """Max of dec_fiber_residual over the 19 phases of the table, at digits."""
    h = 2.0 * pi / n_val
    with localcontext() as ctx:
        ctx.prec = digits
        out = max(
            dec_fiber_residual(
                x,
                STRIP_A + j * (STRIP_B - STRIP_A) / (PHASE_STEPS - 1),
                h,
            )
            for j in range(PHASE_STEPS)
        )
    return float(out)


def integrate_pursuit_orbit(
    n_agents: int = 16,
    x0: float = 0.06,
    psi0: float = 4.0 * pi / 3.0,
    revolutions: int = 3,
    steps_per_rev: int = 30,
    bvp_cells: int = 48,
    bvp_iters: int = 5,
    trace: dict[str, list[float]] | None = None,
) -> dict[str, float]:
    """Integrate the reduced pursuit phase over three full y-revolutions.

    Because dy/dt = V_y > 0 strictly on [A, B], the orbit is parametrized by
    y with exact invariant 1/x + psi = y. The stiff attracting slow manifold
    psi ~ psi* + O(x^4) is resolved by L-stable implicit backward Euler via
    bracketed bisection on [A, B]. Every bracket is checked for a sign
    change at both ends and V_y > 0 is checked at every accepted point,
    so an escape from the strip raises instead of being clipped.
    """
    h = 2.0 * pi / n_agents

    def dpsi_dy(u_val: float, psi_val: float) -> tuple[float, float, float]:
        vx, vy, seg_len, _ = solve_fiber_bvp(
            1.0 / u_val,
            psi_val,
            h,
            cells=bvp_cells,
            iters=bvp_iters,
        )
        return 1.0 + (u_val * u_val) * (vx / vy), vy, seg_len

    psi_star = 2.0 * pi - asin(5.0 / (4.0 * sqrt(2.0))) - pi / 4.0

    def step_be(
        y_cur: float,
        psi_cur: float,
        dy: float,
        tight: bool = False,
    ) -> tuple[float, float]:
        y_next = y_cur + dy
        lo, hi = STRIP_A, STRIP_B
        iters = 36
        if tight:
            cand_lo = max(STRIP_A, psi_star - 1.0e-5)
            cand_hi = min(STRIP_B, psi_star + 5.0e-5)
            f_lo, _, _ = dpsi_dy(y_next - cand_lo, cand_lo)
            f_hi, _, _ = dpsi_dy(y_next - cand_hi, cand_hi)
            if (cand_lo - psi_cur - dy * f_lo < 0.0
                    and cand_hi - psi_cur - dy * f_hi > 0.0):
                lo, hi = cand_lo, cand_hi
                iters = 22
        if (lo, hi) == (STRIP_A, STRIP_B):
            g_lo = lo - psi_cur - dy * dpsi_dy(y_next - lo, lo)[0]
            g_hi = hi - psi_cur - dy * dpsi_dy(y_next - hi, hi)[0]
            if not (g_lo < 0.0 < g_hi):
                raise AssertionError('Strip bracket has no sign change')
        for _ in range(iters):
            mid = 0.5 * (lo + hi)
            fm, _, _ = dpsi_dy(y_next - mid, mid)
            if mid - psi_cur - dy * fm < 0.0:
                lo = mid
            else:
                hi = mid
        psi_next = 0.5 * (lo + hi)
        if dpsi_dy(y_next - psi_next, psi_next)[1] <= 0.0:
            raise AssertionError('Non-positive y-velocity at step')
        return y_next, psi_next

    u_cur = 1.0 / x0
    y0 = u_cur + psi0
    y_cur = y0
    psi_cur = psi0

    bl_dy = [0.0]
    bl_psi = [psi_cur]

    # Stage 1: resolve initial boundary-layer capture onto the slow manifold.
    for _ in range(25):
        y_cur, psi_cur = step_be(y_cur, psi_cur, 4.0e-6, tight=False)
        bl_dy.append(y_cur - y0)
        bl_psi.append(psi_cur)
    x_captured = 1.0 / (y_cur - psi_cur)
    psi_captured = psi_cur

    # Stage 2: integrate three full 2pi revolutions along the slow manifold.
    rev_y = [y_cur]
    rev_x = [x_captured]
    rev_psi = [psi_cur]
    psi_slow_min = psi_cur
    psi_slow_max = psi_cur
    min_loop_len = float('inf')
    max_loop_len = 0.0
    prev_x = x_captured
    post_capture_monotone = True

    dy_rev = (2.0 * pi) / steps_per_rev
    for _ in range(revolutions * steps_per_rev):
        _, vy_now, seg_len = dpsi_dy(y_cur - psi_cur, psi_cur)
        if vy_now <= 0.0:
            raise AssertionError('Non-positive y-velocity during orbit')
        loop_len = n_agents * seg_len
        min_loop_len = min(min_loop_len, loop_len)
        max_loop_len = max(max_loop_len, loop_len)

        y_cur, psi_cur = step_be(y_cur, psi_cur, dy_rev, tight=True)
        x_now = 1.0 / (y_cur - psi_cur)
        rev_y.append(y_cur)
        rev_x.append(x_now)
        rev_psi.append(psi_cur)
        if x_now >= prev_x:
            post_capture_monotone = False
        prev_x = x_now
        psi_slow_min = min(psi_slow_min, psi_cur)
        psi_slow_max = max(psi_slow_max, psi_cur)

    _, vy_end, seg_end = dpsi_dy(y_cur - psi_cur, psi_cur)
    if vy_end <= 0.0:
        raise AssertionError('Non-positive terminal y-velocity')
    min_loop_len = min(min_loop_len, n_agents * seg_end)
    max_loop_len = max(max_loop_len, n_agents * seg_end)

    if trace is not None:
        trace['y0'] = [y0]
        trace['bl_dy'] = bl_dy
        trace['bl_psi'] = bl_psi
        trace['rev_y'] = rev_y
        trace['rev_x'] = rev_x
        trace['rev_psi'] = rev_psi
        trace['psi_star'] = [psi_star]

    return {
        'x_start': x0,
        'x_captured': x_captured,
        'x_end': 1.0 / (y_cur - psi_cur),
        'delta_y': y_cur - y0,
        'psi_start': psi0,
        'psi_captured': psi_captured,
        'psi_end': psi_cur,
        'psi_slow_min': psi_slow_min,
        'psi_slow_max': psi_slow_max,
        'min_loop_len': min_loop_len,
        'max_loop_len': max_loop_len,
        'post_capture_monotone': 1.0 if post_capture_monotone else 0.0,
    }


def fmt_sci_up(val: float, digits: int = 2) -> str:
    """Format a positive float rounded UP in the last printed digit."""
    exp_int = int(f'{val:.{digits}e}'.split('e')[1])
    unit = Fraction(10) ** (exp_int - digits)
    q = Fraction(val) / unit
    mant_int = q.numerator // q.denominator
    if mant_int * unit < Fraction(val):
        mant_int += 1
    if mant_int == 10 ** (digits + 1):
        mant_int = 10 ** digits
        exp_int += 1
    digs = str(mant_int)
    mant = digs[0] + '.' + digs[1:]
    if Fraction(mant) * Fraction(10) ** exp_int < Fraction(val):
        raise AssertionError('Upward rounding fell below the value')
    return rf'{mant} \times 10^{{{exp_int}}}'


def fmt_sci(val: float, digits: int = 2) -> str:
    """Format a positive float in compact scientific notation for LaTeX."""
    raw = f'{val:.{digits}e}'
    mant, exp_str = raw.split('e')
    exp_int = int(exp_str)
    return rf'{mant} \times 10^{{{exp_int}}}'


def main() -> None:
    e = Emitter()

    # 1. Exact integer sign-margin certificates (zero floating-point reliance).
    #    4^2 * 2 = 32 > 25 = 5^2 > 24 = 2^2 * 6
    #    32 * 100 = 3200 > 3025 = 25 * 11^2  =>  H(5 pi / 4) < -1/10
    #    99^2 = 9801 > 9600 = 6 * 40^2       =>  H(17 pi / 12) > 1/100
    #    7^2 = 49 > 48 = 16 * 3              =>  sqrt(6) - sqrt(2) > 1
    e.check('int_32_gt_25', 4 * 4 * 2 > 5 * 5)
    e.check('int_25_gt_24', 5 * 5 > 2 * 2 * 6)
    e.check('int_H_A_margin_1_10', 32 * 100 > 25 * 11 * 11)
    e.check('int_H_B_margin_1_100', 99 * 99 > 6 * 40 * 40)
    e.check('int_cos_margin_1_4', 7 * 7 > 16 * 3)

    h_at_a = 1.0 - 4.0 * sqrt(2.0) / 5.0
    h_at_b = 1.0 - 2.0 * sqrt(6.0) / 5.0
    cos_at_b = -(sqrt(6.0) - sqrt(2.0)) / 4.0
    psi_star = 2.0 * pi - asin(5.0 / (4.0 * sqrt(2.0))) - pi / 4.0
    warp_upper = 1.0 + 1.8 * exp(-1.0)
    warp_rat_upper = Fraction(1, 1) + Fraction(9, 5) * Fraction(1000, 2718)

    e.check('H_A_lt_neg_tenth', h_at_a < -0.1)
    e.check('H_B_gt_hundredth', h_at_b > 0.01)
    e.check('cos_B_lt_neg_quarter', cos_at_b < -0.25)
    e.check('psi_star_in_strip', STRIP_A < psi_star < STRIP_B)
    e.check(
        'H_psi_star_zero',
        abs(1.0 + 0.8 * (sin(psi_star) + cos(psi_star))) < 1e-14,
    )
    e.check('warp_upper_lt_1_67', warp_upper < 1.67)
    e.check('warp_rat_upper_lt_1_67', warp_rat_upper < Fraction(167, 100))

    # 2. 171-sample Dirichlet Green's operator geodesic BVP verification grid.
    n_values = (16, 40, 100)
    x_values = (0.04, 0.03, 0.02)
    phase_steps = PHASE_STEPS
    sample_count = 0
    all_vy_pos = True
    all_inward = True
    all_len_bounds = True
    overall_max_err = 0.0
    grid_errors: dict[tuple[int, float], float] = {}
    grid_max_disp: dict[tuple[int, float], float] = {}

    for n_val in n_values:
        h = 2.0 * pi / n_val
        for x_val in x_values:
            scale = 0.5 * h * exp(-1.0 / x_val)
            errs = []
            disps = []
            for j in range(phase_steps):
                phase = STRIP_A + j * (STRIP_B - STRIP_A) / (phase_steps - 1)
                vx, vy, seg_len, max_disp = solve_fiber_bvp(x_val, phase, h)
                d0, gx, gy = warp_delta_and_grad(x_val, phase + 1.0 / x_val)
                a0 = 1.0 + d0
                if vy <= 0.0:
                    all_vy_pos = False
                if j == 0 and not (vy + vx / (x_val * x_val) > 0.0):
                    all_inward = False
                if j == phase_steps - 1 and not (
                    vy + vx / (x_val * x_val) < 0.0
                ):
                    all_inward = False
                if not (h - 1e-15 <= seg_len <= h * a0 + 1e-15):
                    all_len_bounds = False
                err = hypot(vx + 0.5 * h * gx, vy + 0.5 * h * gy) / scale
                errs.append(err)
                disps.append(max_disp)
                sample_count += 1
            max_err = max(errs)
            grid_errors[(n_val, x_val)] = max_err
            grid_max_disp[(n_val, x_val)] = max(disps)
            overall_max_err = max(overall_max_err, max_err)

    # The x = 0.02 column of the table: decimal, since the double values
    # there are roundoff (6.56e-13 under Python 3.11, 3.97e-14 under 3.14).
    table = {key: val for key, val in grid_errors.items() if key[1] != 0.02}
    for n_val in n_values:
        table[(n_val, 0.02)] = dec_max_residual(0.02, n_val)
    overall_max_err = max(table.values())
    dec_hi = dec_max_residual(0.02, 16, DEC_DIGITS + 10)
    e.check(
        'bvp_x02_decimal_digits_suffice',
        abs(dec_hi - table[(16, 0.02)]) < 1e-4 * dec_hi,
    )
    dec_x03 = dec_max_residual(0.03, 16)
    e.check(
        'bvp_decimal_matches_double_at_x03',
        abs(dec_x03 - grid_errors[(16, 0.03)]) < 1e-2 * dec_x03,
    )
    e.check(
        'bvp_x02_below_x03',
        all(table[(n, 0.02)] < table[(n, 0.03)] for n in n_values),
    )

    e.check('bvp_sample_count_171', sample_count == 171)
    e.check('bvp_all_vy_positive', all_vy_pos)
    e.check('bvp_boundaries_strictly_inward', all_inward)
    e.check('bvp_length_bounds_satisfied', all_len_bounds)
    e.check('bvp_overall_err_lt_1e6', overall_max_err < 1e-6)

    # Discretization stability spot check (512 cells, 10 iterations vs 256, 6).
    vx_256, vy_256, _, _ = solve_fiber_bvp(0.04, STRIP_A, 2.0 * pi / 16, 256, 6)
    vx_512, vy_512, _, _ = solve_fiber_bvp(0.04, STRIP_A, 2.0 * pi / 16, 512, 10)
    scale_ref = 0.5 * (2.0 * pi / 16) * exp(-1.0 / 0.04)
    refine_diff = hypot(vx_512 - vx_256, vy_512 - vy_256) / scale_ref
    e.check('bvp_grid_refinement_stable', refine_diff < 1e-11)

    # 3. Mutated-input negative controls.
    vx0, vy0, _, _ = solve_fiber_bvp(0.03, STRIP_A, 2.0 * pi / 16)
    _, gx0, gy0 = warp_delta_and_grad(0.03, STRIP_A + 1.0 / 0.03)
    scale0 = 0.5 * (2.0 * pi / 16) * exp(-1.0 / 0.03)
    wrong_sign_err = hypot(
        vx0 - 0.5 * (2.0 * pi / 16) * gx0,
        vy0 - 0.5 * (2.0 * pi / 16) * gy0,
    ) / scale0
    e.check('neg_ctrl_wrong_sign_rejected', wrong_sign_err > 100.0)
    e.check('neg_ctrl_cos_vanishes_at_3pi2', abs(cos(1.5 * pi)) < 1e-15)
    e.check('neg_ctrl_H_pi_positive', 1.0 + 0.8 * (sin(pi) + cos(pi)) > 0.19)

    # 4. Numerical reduced 3-revolution pursuit trajectory (N = 16).
    orbit = integrate_pursuit_orbit(
        n_agents=16,
        x0=0.06,
        psi0=4.0 * pi / 3.0,
        revolutions=3,
        steps_per_rev=30,
        bvp_cells=48,
        bvp_iters=5,
    )
    e.check('orbit_post_capture_x_monotone', orbit['post_capture_monotone'] == 1.0)
    e.check(
        'orbit_psi_trapped_in_strip',
        STRIP_A < orbit['psi_slow_min'] and orbit['psi_slow_max'] < STRIP_B,
    )
    e.check('orbit_loop_len_ge_2pi', orbit['min_loop_len'] >= 2.0 * pi - 1e-12)
    e.check('orbit_three_full_revs', orbit['delta_y'] > 6.0 * pi)
    # Refinement: halve the y-step and refine the BVP grid; compare endpoints.
    orbit_fine = integrate_pursuit_orbit(
        n_agents=16,
        x0=0.06,
        psi0=4.0 * pi / 3.0,
        revolutions=3,
        steps_per_rev=60,
        bvp_cells=96,
        bvp_iters=8,
    )
    orbit_refine = max(
        abs(orbit_fine['x_end'] - orbit['x_end']) / orbit['x_end'],
        abs(orbit_fine['psi_end'] - orbit['psi_end']),
    )
    # Tight bisection bracket has width 6e-5 and 22 halvings.
    bisect_res = 6.0e-5 / 2**22
    e.check('orbit_refine_within_bisection', orbit_refine <= bisect_res)

    # Emit computed quantities only (input config & Lean counts belong in claims.toml).
    e.emit('bvp_sample_count', sample_count, note='Total (N, x, phase) BVP velocity diagnostic samples')
    e.emit('h_at_a_dec', f'{h_at_a:.6f}', note='Exact value 1 - 4 sqrt(2) / 5 at A = 5pi/4')
    e.emit('h_at_b_dec', f'{h_at_b:.6f}', note='Exact value 1 - 2 sqrt(6) / 5 at B = 17pi/12')
    e.emit('cos_at_b_dec', f'{cos_at_b:.6f}', note='Exact maximum cos(17pi/12) = -(sqrt(6) - sqrt(2)) / 4 on [A, B]')
    e.emit('psi_star_dec', f'{psi_star:.5f}', note='Attracting nullcline zero H(psi*) = 0 inside (5pi/4, 17pi/12)')
    e.emit('warp_upper_dec', f'{warp_upper:.4f}', note='Global upper bound 1 + (9/5) exp(-1) on a(x, y)')
    e.emit('max_scaled_err_sci', fmt_sci(overall_max_err, 2), note='Maximum scaled velocity residual across all 171 samples')
    e.emit('err_n16_x04', fmt_sci(table[(16, 0.04)], 2), note='Max scaled velocity error at N=16, x=0.04')
    e.emit('err_n16_x03', fmt_sci(table[(16, 0.03)], 2), note='Max scaled velocity error at N=16, x=0.03')
    e.emit('err_n16_x02', fmt_sci(table[(16, 0.02)], 2), note='Max scaled velocity error at N=16, x=0.02 (30-digit decimal evaluation)')
    e.emit('err_n40_x04', fmt_sci(table[(40, 0.04)], 2), note='Max scaled velocity error at N=40, x=0.04')
    e.emit('err_n40_x03', fmt_sci(table[(40, 0.03)], 2), note='Max scaled velocity error at N=40, x=0.03')
    e.emit('err_n40_x02', fmt_sci(table[(40, 0.02)], 2), note='Max scaled velocity error at N=40, x=0.02 (30-digit decimal evaluation)')
    e.emit('err_n100_x04', fmt_sci(table[(100, 0.04)], 2), note='Max scaled velocity error at N=100, x=0.04')
    e.emit('err_n100_x03', fmt_sci(table[(100, 0.03)], 2), note='Max scaled velocity error at N=100, x=0.03')
    e.emit('err_n100_x02', fmt_sci(table[(100, 0.02)], 2), note='Max scaled velocity error at N=100, x=0.02 (30-digit decimal evaluation)')
    e.emit('disp_n16_x04_sci', fmt_sci_up(grid_max_disp[(16, 0.04)], 2), note='Upper-rounded max base displacement over the 256 cell midpoints at N=16, x=0.04')
    e.emit('disp_n16_x02_sci', fmt_sci_up(grid_max_disp[(16, 0.02)], 2), note='Upper-rounded max base displacement over the 256 cell midpoints at N=16, x=0.02')
    e.emit('refine_diff_sci', fmt_sci(refine_diff, 0), note='Grid-refinement stability diff (512/10 vs 256/6) at N=16, x=0.04, one digit: 4.08e-12 under Python 3.11, 3.97e-12 under 3.14')
    e.emit('orbit_x_start', f"{orbit['x_start']:.4f}", note='Initial base coordinate x(0) in 3-revolution integration')
    e.emit('orbit_x_captured', f"{orbit['x_captured']:.4f}", note='Base coordinate x immediately after boundary-layer capture')
    e.emit('orbit_x_end', f"{orbit['x_end']:.4f}", note='Final base coordinate x after 3 full revolutions')
    e.emit('orbit_delta_y', f"{orbit['delta_y']:.3f}", note='Total accumulated y-displacement (> 6 pi radians)')
    e.emit('orbit_psi_min', f"{orbit['psi_slow_min']:.6f}", note='Minimum slow-manifold phase psi = y - 1/x over 3 revolutions')
    e.emit('orbit_psi_max', f"{orbit['psi_slow_max']:.6f}", note='Maximum slow-manifold phase psi = y - 1/x over 3 revolutions')
    e.emit('orbit_bisect_res_sci', fmt_sci_up(bisect_res), note='Upper-rounded tight-bisection resolution 6e-5/2^22; the refined run (60 steps/rev, 96 cells, 8 iters) matches the base run (30, 48, 5) in psi_end and relative x_end within it')
    e.emit('orbit_min_len', f"{orbit['min_loop_len']:.6f}", note='Minimum computed total loop length along the reduced trajectory (checked >= 2pi - 1e-12)')

    e.save()


if __name__ == '__main__':
    main()
