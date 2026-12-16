import Target

namespace BluhmDeterminants

def den (t : ℝ) := 1+t^2
def sNum (t : ℝ) := 2*t
def cNum (t : ℝ) := 1-t^2

def z1 (r t : ℝ) := 12*(2+r)*sNum t - 4*r*den t
def z2 (r t : ℝ) :=
  6*(8*(12+7*r)*sNum t*den t+12*(12+7*r)*sNum t*cNum t+
    6*(54+31*r)*cNum t*den t+6*(2+r)*(cNum t^2-sNum t^2)+(181*r+318)*den t^2)
def z3 (r t : ℝ) := -6*sNum t+12*(2+r)*cNum t+(14*r+21)*den t

def h (t : ℝ) := den t-cNum t
def k (r t : ℝ) := (2*r-3)*den t-3*sNum t
def n (r t : ℝ) := 9*h t^2+k r t^2
def a (r t : ℝ) := -r*n r t+36*h t*den t
def b (r t : ℝ) := -24*k r t*den t
def c (r t : ℝ) := -(6+4*r)*n r t-36*h t*den t

def u (r t : ℝ) := a r t*(z1 r t^2+z2 r t)+b r t*z1 r t*z3 r t+c r t*z3 r t^2
def v (r t : ℝ) := 2*a r t*z1 r t+b r t*z3 r t

-- Polynomial identity in t modulo r^2 = 3. The certificate uses Horner form.
private theorem factor_product (r t : ℝ) (hr : r^2=3) :
    u r t^2 - v r t^2*z2 r t =
      46656 * ((t-1)^2*den t^2*(t^2-(4*r+6)*t+1)^2*
        (t^2-(8*r+12)*t+56*r+97)^2) * ((-219+124*r)*den t-18*t) := by
  unfold u v a b c n h k z1 z2 z3 sNum cNum den
  linear_combination (
    r*(r*(r*(r*(r*(r*(r*(r*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(16384*t - 196608) + 1703936) - 7274496) + 27394048) - 50135040) + 182583296) - 148439040) + 608272384) - 231014400) + 1096417280) - 198770688) + 1089863680) - 89849856) + 563216384) - 16711680) + 118374400)
      + t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(577536 - 122880*t) - 4214784) - 4362240) + 64143360) - 373616640) + 843829248) - 2361053184) + 3303874560) - 6388813824) + 6200709120) - 8658726912) + 6169952256) - 5757358080) + 3147509760) - 1495068672) + 649986048)
      + t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(582720*t - 875520) + 21199872) - 38661120) + 213285120) - 874699776) + 3872815104) - 8503593984) + 15700806528) - 30246073344) + 27281058816) - 47902123008) + 21876165888) - 34932741120) + 6484279296) - 9610011648) - 131487168)
      + t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(-1542528*t - 6550272) - 32007168) - 61500672) + 867773952) - 2284588800) + 14380766208) - 21248319744) + 68179910400) - 64692893952) + 139386479616) - 85592049408) + 122807213568) - 50998904064) + 33689152512) - 11081067264) - 4428964224)
      + t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(2401056*t + 25536384) + 107215488) - 603186048) + 1325286144) - 14413064832) + 32150127744) - 94885312896) + 155866918464) - 230468118912) + 340269676416) - 195868326528) + 333802833408) - 11606094720) + 116734089600) + 34895083392) - 1736329824)
      + t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(-899424*t - 50580288) - 52119936) + 587124288) + 644391936) + 76860259776) - 375343362432) + 731492783424) - 1394485129152) + 1505245778496) - 1925374935168) + 1178475044544) - 1165547646720) + 386759396160) - 251970196608) + 58259901888) + 6648669216)
      + t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(26383968 - 3628476*t) + 2216160) + 1936216224) - 75953677968) + 646805354976) - 2531634784992) + 5404443195168) - 8615102714856) + 11908360263456) - 11854657730016) + 10316454697440) - 7613533368720) + 3303007219872) - 1921097090592) + 135365113440) - 2793999420)
      + t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(4424544*t + 81756864) - 877288320) + 20767440960) - 256484579328) + 1418957839296) - 5209382553984) + 10597102675776) - 16617343399488) + 23554269080640) - 22013268974208) + 21407155823808) - 13755792957696) + 7569158260032) - 3426970882176) + 517440996288) - 20883186720)
      + t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(65668320 - 2924748*t) - 3546532512) + 40880197152) - 212093941968) + 1029713853024) - 3503615033952) + 6621714315936) - 10803196992456) + 14526358966944) - 13962163961952) + 13597742903904) - 8512287041232) + 5199518410272) - 2080556318880) + 495319481568) - 22300946892) * hr

theorem product_nonpositive (r t : ℝ) (hr : r^2=3) (hr0 : 0 ≤ r) (ht : 0 ≤ t) :
    u r t^2 - v r t^2*z2 r t ≤ 0 := by
  have hr' : 124*r ≤ 219 := by nlinarith
  have hd : 0 ≤ den t := by unfold den; positivity
  have he : (-219+124*r)*den t-18*t ≤ 0 := by
    have hh := mul_nonpos_of_nonpos_of_nonneg (show -219+124*r ≤ 0 by linarith) hd
    linarith
  rw [factor_product r t hr]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) he

-- Multiplying the values at the conjugate roots removes odd powers of y.
private theorem pair_product (a b c x y z : ℝ) (hz : z ≠ 0) :
    (a*((x-y)/z)^2 + b*((x-y)/z) + c) *
      (a*((x+y)/z)^2 + b*((x+y)/z) + c) * z^4 =
      (a*(x^2+y^2)+b*x*z+c*z^2)^2 - (2*a*x+b*z)^2*y^2 := by
  field_simp
  ring

end BluhmDeterminants


namespace BluhmDeterminants

-- After multiplying by the positive denominator, the determinant is quadratic in β.
private theorem scaled_polynomial (θ β t : ℝ)
    (hs : Real.sin θ * den t = sNum t) (hc : Real.cos θ * den t = cNum t) :
    (36*(6+4*Real.sqrt 3+Real.sqrt 3*β^2)*den t^2)*(bluhmC6 θ β).det =
      a (Real.sqrt 3) t*β^2+b (Real.sqrt 3) t*β+c (Real.sqrt 3) t := by
  let r := Real.sqrt 3
  have hr : r*r = 3 := by dsimp [r]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hrp : 0 < r := by dsimp [r]; positivity
  have hq : 0 < den t := by unfold den; positivity
  have hd : 0 < 6+4*r+r*β^2 := by positivity
  have hr' : 2/r = 2*r/3 := by
    field_simp
    nlinarith
  rw [bluhmC6, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold bluhmC6Alpha
  change _ = a r t*β^2+b r t*β+c r t
  rw [show Real.sqrt 3 = r by rfl, hr']
  unfold a b c n h k
  rw [(eq_div_iff hq.ne').2 hs, (eq_div_iff hq.ne').2 hc]
  field_simp [hd.ne', hq.ne']
  ring

private theorem half_angle_parameter (s c : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hh : s^2+c^2=1) :
    let t := s/(1+c)
    0 ≤ t ∧ s*den t = sNum t ∧ c*den t = cNum t := by
  dsimp only
  have hp : 0 < 1+c := by linarith
  refine ⟨div_nonneg hs hp.le,?_,?_⟩
  · unfold den sNum
    field_simp
    linear_combination s*hh
  · unfold den cNum
    field_simp
    linear_combination (c+1)*hh

theorem determinant_product (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi/2)) :
    (bluhmC6 θ (bluhmC6BetaMinus θ)).det * (bluhmC6 θ (bluhmC6BetaPlus θ)).det ≤ 0 := by
  let r := Real.sqrt 3
  let s := Real.sin θ
  let cθ := Real.cos θ
  let t := s/(1+cθ)
  have hr : r^2=3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hs : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have hc : 0 ≤ cθ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩
  obtain ⟨ht,hts,htc⟩ := half_angle_parameter s cθ hs hc (Real.sin_sq_add_cos_sq θ)
  have hq : 0 < den t := by unfold den; positivity
  have hd0 : 0 < bluhmC6Zeta3 θ := by
    have hs1 : s ≤ 1 := Real.sin_le_one _
    have hprod := mul_nonneg (show 0 ≤ 12*(2+r) by positivity) hc
    change 0 < -6*s+12*(2+r)*cθ+14*r+21
    linarith
  have hz1 : bluhmC6Zeta1 θ * den t = z1 r t := by
    unfold z1 bluhmC6Zeta1
    change (12*(2+r)*s-4*r)*den t = _
    rw [← hts]
    ring
  have hz3 : bluhmC6Zeta3 θ * den t = z3 r t := by
    unfold z3 bluhmC6Zeta3
    change (-6*s+12*(2+r)*cθ+14*r+21)*den t = _
    rw [← hts,← htc]
    ring
  let S := 8*(12+7*r)*s + 12*(12+7*r)*s*cθ + 6*(54+31*r)*cθ +
    6*(2+r)*(cθ^2-s^2)+181*r+318
  have hS : 0 ≤ S := by
    have hb : -1 ≤ cθ^2-s^2 := by linarith [Real.sin_sq_add_cos_sq θ, sq_nonneg cθ]
    have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 6*(2+r) by positivity)
    have ha := mul_nonneg (show 0 ≤ 8*(12+7*r) by positivity) hs
    have hb' := mul_nonneg (mul_nonneg (show 0 ≤ 12*(12+7*r) by positivity) hs) hc
    have hc' := mul_nonneg (show 0 ≤ 6*(54+31*r) by positivity) hc
    dsimp [S]
    linarith
  have hz2expr : bluhmC6Zeta2 θ = Real.sqrt 6 * Real.sqrt S := by
    unfold bluhmC6Zeta2
    rw [Real.sin_two_mul,Real.cos_two_mul]
    have hcos : 2*cθ^2 - 1 = cθ^2-s^2 := by
      linarith only [show s^2+cθ^2=1 from Real.sin_sq_add_cos_sq θ]
    change Real.sqrt 6 * Real.sqrt
      (8*(12+7*r)*s + 6*(12+7*r)*(2*s*cθ) + 6*(54+31*r)*cθ +
        6*(2+r)*(2*cθ^2-1) + 181*r+318) = _
    rw [hcos]
    congr 1
    apply congrArg Real.sqrt
    unfold S
    ring
  let z := bluhmC6Zeta2 θ * den t
  have hzz : z^2 = z2 r t := by
    dsimp [z]
    rw [hz2expr,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),Real.sq_sqrt hS]
    unfold z2 S
    rw [← hts,← htc]
    ring
  have hz3p : 0 < z3 r t := hz3 ▸ mul_pos hd0 hq
  have hminus : bluhmC6BetaMinus θ = (z1 r t-z)/z3 r t := by
    unfold bluhmC6BetaMinus
    dsimp [z]
    rw [← hz1,← hz3]
    field_simp
  have hplus : bluhmC6BetaPlus θ = (z1 r t+z)/z3 r t := by
    unfold bluhmC6BetaPlus
    dsimp [z]
    rw [← hz1,← hz3]
    field_simp
  let m := bluhmC6BetaMinus θ
  let p := bluhmC6BetaPlus θ
  let P (β : ℝ) := a r t*β^2+b r t*β+c r t
  have hpair : P m * P p * z3 r t^4 = u r t^2 - v r t^2*z2 r t := by
    dsimp only [P,m,p]
    rw [hminus,hplus,pair_product _ _ _ _ _ _ hz3p.ne', hzz]
    rfl
  have hnp := product_nonpositive r t hr hr0 ht
  have hP : P m * P p ≤ 0 := nonpos_of_mul_nonpos_left (hpair ▸ hnp) (pow_pos hz3p _)
  have hm := scaled_polynomial θ m t hts htc
  have hp := scaled_polynomial θ p t hts htc
  change _ * (bluhmC6 θ m).det = P m at hm
  change _ * (bluhmC6 θ p).det = P p at hp
  by_contra! hpos
  change 0 < (bluhmC6 θ m).det * (bluhmC6 θ p).det at hpos
  have hM : 0 < 36*(6+4*r+r*m^2)*den t^2 := by positivity
  have hP' : 0 < 36*(6+4*r+r*p^2)*den t^2 := by positivity
  have hproduct : 0 < P m * P p := by
    rw [← hm, ← hp]
    rw [mul_mul_mul_comm]
    exact mul_pos (mul_pos hM hP') hpos
  exact (not_lt_of_ge hP) hproduct

end BluhmDeterminants
