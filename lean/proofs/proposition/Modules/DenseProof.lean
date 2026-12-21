import Target

-- DenseDefs
noncomputable section
namespace DZero

def freq (m : ℕ) : ℝ := ((m:ℝ)+1)^3
def gap (m : ℕ) : ℝ := freq (m+1) - freq m
def slope (m : ℕ) : ℝ := Real.log (freq (m+1) / freq m) / gap m
def line (n m : ℕ) : ℝ := 100 * Real.log ((m:ℝ)+1) - n * slope m

def cost : ℕ → ℝ
  | 0 => 0
  | m+1 => cost m + 100 * Real.log ((m:ℝ)+1) * gap m

def term (n : ℕ) (z : ℂ) (m : ℕ) : ℂ :=
  (freq m : ℂ)^n * Complex.exp ((freq m : ℂ)*z - (cost m : ℂ))

def series (n : ℕ) (z : ℂ) := ∑' m, term n z m

theorem freq_pos (m : ℕ) : 0 < freq m := by
  unfold freq
  positivity

theorem gap_eq (m : ℕ) : gap m = 3*(m:ℝ)^2 + 9*m + 7 := by
  unfold gap freq
  push_cast
  ring

theorem gap_pos (m : ℕ) : 0 < gap m := by
  rw [gap_eq]
  positivity

end DZero
end

-- DenseRatio
namespace DZero

theorem term_ne (n : ℕ) (z : ℂ) (m : ℕ) : term n z m ≠ 0 := by
  have h : (freq m : ℂ) ≠ 0 := by exact_mod_cast (freq_pos m).ne'
  exact mul_ne_zero (pow_ne_zero _ h) (Complex.exp_ne_zero _)

theorem term_step (n : ℕ) (z : ℂ) (m : ℕ) :
    term n z (m+1) = term n z m *
      Complex.exp ((gap m : ℂ) * (z - (line n m : ℂ))) := by
  have h := freq_pos m
  have h' := freq_pos (m+1)
  have g := gap_pos m
  have t : (gap m : ℂ) * (z - (line n m : ℂ)) =
      ((n:ℂ) * (Real.log (freq (m+1)/freq m) : ℂ)) +
      (((freq (m+1) : ℂ)*z - (cost (m+1):ℂ)) - ((freq m:ℂ)*z - (cost m:ℂ))) := by
    have ne : (gap m : ℂ) ≠ 0 := by exact_mod_cast g.ne'
    rw [cost,line,slope]
    push_cast
    have he : (freq (m+1) : ℂ) = gap m + (freq m:ℂ) := by
      rw [gap]
      push_cast
      ring
    generalize (Real.log (freq (m+1) / freq m) : ℂ) = L
    rw [he]
    field_simp
    ring
  have u : Complex.exp ((n:ℂ) * (Real.log (freq (m+1)/freq m) : ℂ)) =
      ((freq (m+1):ℂ)/(freq m:ℂ))^n := by
    rw [Complex.exp_nat_mul,← Complex.ofReal_exp,Real.exp_log (div_pos h' h)]
    push_cast
    rfl
  unfold term
  rw [t,Complex.exp_add,u,Complex.exp_sub _ ((freq m:ℂ)*z - (cost m:ℂ)),div_pow]
  have ne : (freq m : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have nn := Complex.exp_ne_zero ((freq m:ℂ)*z - (cost m:ℂ))
  field_simp

theorem norm_step (n : ℕ) (z : ℂ) (m : ℕ) :
    ‖term n z (m+1)‖ = ‖term n z m‖ * Real.exp (gap m * (z.re - line n m)) := by
  rw [term_step,norm_mul,Complex.norm_exp]
  simp

end DZero

-- DenseLines
namespace DZero

open Filter Topology

private theorem log_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b-a)/b ≤ Real.log (b/a) ∧ Real.log (b/a) ≤ (b-a)/a := by
  have u := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have v := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne'] at u
  rw [Real.log_div hb.ne' ha.ne'] at v ⊢
  rw [sub_div, div_self hb.ne', sub_div, div_self ha.ne']
  constructor <;> linarith

theorem slope_bounds (m : ℕ) : 1 / freq (m+1) ≤ slope m ∧ slope m ≤ 1 / freq m := by
  have h := log_bounds (freq_pos m) (freq_pos (m+1))
  unfold slope
  rw [le_div_iff₀ (gap_pos m), div_le_iff₀ (gap_pos m), div_mul_eq_mul_div,
    div_mul_eq_mul_div, one_mul]
  exact h

private theorem log_step (m : ℕ) :
    1 / ((m : ℝ)+2) ≤ Real.log ((m:ℝ)+2) - Real.log ((m:ℝ)+1) ∧
    Real.log ((m:ℝ)+2) - Real.log ((m:ℝ)+1) ≤ 1 / ((m : ℝ)+1) := by
  have h := log_bounds (a := (m:ℝ)+1) (b := (m:ℝ)+2) (by positivity) (by positivity)
  rw [Real.log_div (by positivity) (by positivity), show (m:ℝ)+2-(m+1)=1 by ring] at h
  exact h

theorem line_gap (n m : ℕ) : 100 / ((m:ℝ)+2) ≤ line n (m+1) - line n m := by
  have h := (slope_bounds (m+1)).2.trans (slope_bounds m).1
  have v := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  unfold line
  rw [Nat.cast_succ, show (m:ℝ)+1+1=m+2 by ring, show (100:ℝ) / (m+2) =
    100 * (1 / ((m:ℝ)+2)) by ring]
  linarith only [v, (log_step m).1]

private theorem ratio (m : ℕ) :
    freq (m+1+1) / freq m - 1 ≤ 26 / ((m:ℝ)+1) := by
  unfold freq
  push_cast
  field_simp
  nlinarith only [sq_nonneg (m:ℝ), Nat.cast_nonneg (α := ℝ) m]

private theorem jump (n m : ℕ) {x : ℝ} (hx : x ≤ line n (m+1)) :
    line n (m+1) - line n m ≤
      100 / ((m:ℝ)+1) + (100 * Real.log ((m:ℝ)+2) - x) * (26 / ((m:ℝ)+1)) := by
  unfold line at hx ⊢
  rw [Nat.cast_succ, show (m:ℝ)+1+1=m+2 by ring] at hx ⊢
  have u := mul_le_mul_of_nonneg_left (slope_bounds m).2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have v := mul_le_mul_of_nonneg_left (slope_bounds (m+1)).1
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [← mul_div_assoc, mul_one] at u v
  have sub : (n:ℝ)/freq m - n/freq (m+1+1) ≤
      (100 * Real.log ((m:ℝ)+2) - x) * (26 / ((m:ℝ)+1)) := by
    calc
      _ = (n:ℝ)/freq (m+1+1) * (freq (m+1+1) / freq m - 1) := by
        rw [mul_sub, mul_one, ← mul_div_assoc, div_mul_cancel₀ _ (freq_pos _).ne']
      _ ≤ (n:ℝ)/freq (m+1+1) * (26 / ((m:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (ratio m) (div_nonneg (by positivity) (freq_pos _).le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hx, v]) (by positivity)
  rw [show (100:ℝ) / ((m:ℝ)+1) = 100 * (1 / ((m:ℝ)+1)) by ring]
  linarith only [u, v, (log_step m).2, sub]

private theorem small_jump (x : ℝ) :
    Tendsto (fun m : ℕ => 100 / ((m:ℝ)+1) +
      (100 * Real.log ((m:ℝ)+2) - x) * (26 / ((m:ℝ)+1))) atTop (𝓝 0) := by
  have tm : Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2:ℝ)))
  have tl : Tendsto (fun m : ℕ => Real.log ((m:ℝ)+2) / ((m:ℝ)+1)) atTop (𝓝 0) := by
    have t := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp tm
    simpa only [Function.comp_def, pow_one, one_mul, add_assoc,
      show (2:ℝ)+ -1=1 by norm_num] using t
  have ti : Tendsto (fun m : ℕ => (1:ℝ) / ((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1:ℝ))))
  have t := (ti.const_mul (100:ℝ)).add
    (((tl.const_mul (100:ℝ)).sub (ti.const_mul x)).mul_const 26)
  simp only [mul_zero, sub_zero, zero_mul, add_zero] at t
  apply t.congr'
  filter_upwards with m
  ring

private theorem reaches (x : ℝ) (n K : ℕ) : ∃ k : ℕ, x ≤ line n (K+k) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp ((x+n)/100))
  refine ⟨k, ?_⟩
  have hm : Real.exp ((x+n)/100) < ((K+k:ℕ):ℝ)+1 := hk.trans_le (by push_cast; linarith)
  have hg := (Real.lt_log_iff_exp_lt (by positivity)).mpr hm
  have hf : 1 ≤ freq (K+k) := one_le_pow₀ (by push_cast; linarith)
  have hs : slope (K+k) ≤ 1 := (slope_bounds _).2.trans
    ((div_le_iff₀ (freq_pos _)).mpr (by simpa))
  have hv := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  unfold line
  linarith

theorem approach (x ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ m ≥ K, |line n m - x| < ε := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((small_jump x).eventually (gt_mem_nhds hε))
  let a := max K M
  have hs : 0 < slope a :=
    (div_pos one_pos (freq_pos _)).trans_le (slope_bounds a).1
  obtain ⟨N,hN⟩ := exists_nat_gt ((100 * Real.log ((a:ℝ)+1) - x) / slope a)
  refine ⟨N, fun n hn => ?_⟩
  have ha : line n a < x := by
    have h := (div_lt_iff₀ hs).mp (hN.trans_le (Nat.cast_le.mpr hn))
    unfold line
    linarith only [h]
  classical
  have ex := reaches x n a
  have high := Nat.find_spec ex
  have nz : Nat.find ex ≠ 0 := by
    intro e
    rw [e, Nat.add_zero] at high
    exact ha.not_ge high
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have low := Nat.find_min ex (show k < Nat.find ex by omega)
  rw [hk] at high
  change x ≤ line n (a+k+1) at high
  refine ⟨a+k+1, by have : K ≤ a := le_max_left _ _; omega, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr high)]
  exact lt_of_le_of_lt (sub_le_sub_left (lt_of_not_ge low).le _)
    ((jump n _ high).trans_lt (hM (a+k) ((le_max_right K M).trans (Nat.le_add_right a k))))

end DZero

-- DenseCenter
namespace DZero

private theorem phase (x y g : ℝ) (hg : 0 < g) :
    ∃ z : ℂ, z.re = x ∧ Complex.exp ((g : ℂ) * (z - (x : ℂ))) = -1 ∧
      |z.im - y| ≤ Real.pi / g := by
  let k : ℤ := ⌊y*g / (2*Real.pi)⌋
  let t : ℝ := ((k : ℝ) * (2*Real.pi) + Real.pi) / g
  let z : ℂ := x + (t : ℂ) * Complex.I
  have he : g*t = (k : ℝ) * (2*Real.pi) + Real.pi := by
    unfold t
    exact mul_div_cancel₀ _ hg.ne'
  refine ⟨z, by simp [z], ?_, ?_⟩
  · have hz : (g : ℂ) * (z - (x : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      calc
        _ = ((g*t : ℝ) : ℂ) * Complex.I := by
          simp only [z, Complex.ofReal_mul]
          ring
        _ = _ := by rw [he]; push_cast; ring
    rw [hz, Complex.exp_add_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
  · have hp : 0 < 2*Real.pi := by positivity
    have hlo : (k : ℝ) * (2*Real.pi) ≤ y*g := (le_div_iff₀ hp).mp (Int.floor_le _)
    have hhi : y*g < ((k : ℝ)+1) * (2*Real.pi) :=
      (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    rw [show z.im = t by simp [z], le_div_iff₀ hg, ← abs_of_pos hg, ← abs_mul]
    rw [abs_le]
    constructor <;> linarith only [he, hlo, hhi]

theorem centers (a : ℂ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (m : ℕ) (z : ℂ), z.re = line n m ∧
      Complex.exp ((gap m : ℂ) * (z - (line n m : ℂ))) = -1 ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → dist (z + w / (gap m : ℂ)) a < ε := by
  have he' : 0 < ε/2 := half_pos he
  obtain ⟨K,hK⟩ := exists_nat_gt ((Real.pi + 1) / (ε/2))
  obtain ⟨N,hN⟩ := approach a.re (ε/2) he' K
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m,hm,ha⟩ := hN n hn
  have hg := gap_pos m
  have hs : (Real.pi + 1) / gap m < ε/2 := by
    have hkg : (K : ℝ) ≤ gap m := by
      rw [gap_eq]
      have hkm : (K:ℝ) ≤ m := Nat.cast_le.mpr hm
      nlinarith [sq_nonneg (m:ℝ), Nat.cast_nonneg (α := ℝ) m]
    rw [div_lt_iff₀ hg, mul_comm]
    exact (div_lt_iff₀ he').mp (hK.trans_le hkg)
  obtain ⟨z,hx,hphase,hy⟩ := phase (line n m) a.im (gap m) hg
  refine ⟨m,z,hx,hphase,fun w hw => ?_⟩
  have hv : ‖w / (gap m : ℂ)‖ ≤ 1 / gap m := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
    exact div_le_div_of_nonneg_right hw hg.le
  have hz := Complex.norm_le_abs_re_add_abs_im (z-a)
  rw [Complex.sub_re, Complex.sub_im, hx] at hz
  rw [dist_eq_norm, add_sub_right_comm]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [add_div] at hs
  linarith only [ha, hy, hv, hz, hs]

end DZero

-- DenseTail
namespace DZero

open Filter Topology

theorem low_tail (u : ℕ → ℂ) (m : ℕ) (h : ∀ i < m, 1001 * ‖u i‖ ≤ ‖u (i+1)‖) :
    1000 * ‖∑ i ∈ Finset.range m, u i‖ ≤ ‖u m‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have s := ih (fun i e => h i (by omega))
    linarith [norm_add_le (∑ i ∈ Finset.range m, u i) (u m), h m (by omega)]

theorem high_tail (u : ℕ → ℂ) (m k : ℕ)
    (h : ∀ i ≥ m, 1001 * ‖u (i+1)‖ ≤ ‖u i‖) :
    1000 * ‖∑ i ∈ Finset.range k, u (m+1+i)‖ ≤ ‖u m‖ := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have s := ih (m+1) (fun i e => h i (by omega))
    have eq : (∑ i ∈ Finset.range k, u (m+1+(i+1))) =
        ∑ i ∈ Finset.range k, u (m+1+1+i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg u (by omega)
    rw [eq,Nat.add_zero]
    linarith [norm_add_le (∑ i ∈ Finset.range k, u (m+1+1+i)) (u (m+1)),h m le_rfl]

theorem tail_bound (u : ℕ → ℂ) (m : ℕ) (su : Summable u)
    (l : ∀ i < m, 1001 * ‖u i‖ ≤ ‖u (i+1)‖)
    (r : ∀ i ≥ m+1, 1001 * ‖u (i+1)‖ ≤ ‖u i‖) :
    1000 * ‖(∑' i, u i) - (u m + u (m+1))‖ ≤ ‖u m‖ + ‖u (m+1)‖ := by
  have b := low_tail u m l
  have q := su.hasSum.tendsto_sum_nat
  have cv := (tendsto_const_nhds (x := (1000:ℝ))).mul
    ((q.sub (tendsto_const_nhds (x := u m + u (m+1)))).norm)
  apply le_of_tendsto cv
  filter_upwards [eventually_ge_atTop (m+2)] with k hk
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Finset.sum_range_add,Finset.sum_range_succ _ (m+1),Finset.sum_range_succ _ m]
  let X := ∑ i ∈ Finset.range m, u i
  let Y := ∑ i ∈ Finset.range a, u (m+2+i)
  have e : X + u m + u (m+1) + Y - (u m + u (m+1)) = X + Y := by abel
  rw [e]
  have hy : 1000 * ‖Y‖ ≤ ‖u (m+1)‖ := high_tail u (m+1) a r
  have hx : 1000 * ‖X‖ ≤ ‖u m‖ := b
  linarith [norm_add_le X Y]

end DZero

-- DenseDecay
namespace DZero

theorem gap_big (i : ℕ) : (i:ℝ)+2 ≤ gap i := by
  rw [gap_eq]
  nlinarith [sq_nonneg (i:ℝ), Nat.cast_nonneg (α := ℝ) i]

theorem gain {x : ℝ} (hx : 99 ≤ x) : 1001 ≤ Real.exp x := by
  have e : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ (2:ℝ)^10 := by norm_num
    _ ≤ (Real.exp 1)^10 := pow_le_pow_left₀ (by norm_num) e _
    _ = Real.exp ((10:ℕ) * (1:ℝ)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp x := Real.exp_le_exp.mpr (by push_cast; linarith)

theorem line_mono (n : ℕ) : Monotone (line n) := by
  apply monotone_nat_of_le_succ
  intro m
  have h := line_gap n m
  have : 0 < (100:ℝ)/(m+2) := by positivity
  linarith

theorem big_step {b g t : ℝ} (pos : 0 < b) (bg : b ≤ g)
    (ht : 100/b - 1/b ≤ t) : 1001 ≤ Real.exp (g*t) := by
  apply gain
  calc
    (99:ℝ) = b*(100/b-1/b) := by field_simp; ring
    _ ≤ g*t := mul_le_mul bg ht (sub_nonneg.mpr (by gcongr; norm_num)) (by linarith)

theorem decay (n m : ℕ) (z : ℂ)
    (h : |z.re - line n m| ≤ 1/gap m) :
    (∀ i < m, 1001 * ‖term n z i‖ ≤ ‖term n z (i+1)‖) ∧
    (∀ i ≥ m+1, 1001 * ‖term n z (i+1)‖ ≤ ‖term n z i‖) := by
  obtain ⟨l,u⟩ := abs_le.mp h
  constructor
  · intro i hi
    have hm := line_mono n (show i+1 ≤ m from hi)
    have c : 1 / gap m ≤ 1 / ((i:ℝ)+2) :=
      one_div_le_one_div_of_le (by positivity) ((by gcongr : (i:ℝ)+2 ≤ m+2).trans (gap_big m))
    have e := big_step (by positivity) (gap_big i)
      (t := z.re - line n i) (by linarith [line_gap n i])
    rw [norm_step,mul_comm 1001]
    exact mul_le_mul_of_nonneg_left e (norm_nonneg _)
  intro i hi
  have hm := line_mono n hi
  have c : 1 / gap m ≤ 1 / ((m:ℝ)+2) :=
    one_div_le_one_div_of_le (by positivity) (gap_big m)
  have t : (m:ℝ)+2 ≤ gap i := by
    apply le_trans _ (gap_big i)
    gcongr
    omega
  have e := big_step (by positivity) t
    (t := line n i - z.re) (by linarith [line_gap n m])
  rw [norm_step,show z.re - line n i = -(line n i - z.re) by ring,mul_neg, Real.exp_neg,
    ← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr
    (by rw [mul_comm 1001]; exact mul_le_mul_of_nonneg_left e (norm_nonneg _))

end DZero

-- DenseMinimum
namespace DZero

open Metric

theorem small_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (bound : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖f w - (1 - Complex.exp w)‖ ≤ 1/100) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ f w = 0 := by
  by_contra! hn
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1/2) := mem_ball_self (by norm_num)
  have hd : DifferentiableOn ℂ (fun w => (f w)⁻¹) (closedBall (0 : ℂ) (1/2)) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    exact ((hf w).inv (hn w (by linarith))).differentiableWithinAt
  obtain ⟨w,hw,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨0,h0⟩ (hd.diffContOnCl_ball Set.Subset.rfl)
  rw [frontier_ball _ (by norm_num), mem_sphere, dist_zero_right] at hw
  have hw' : ‖w‖ ≤ 1 := by linarith
  have hmin : ‖(f 0)⁻¹‖ ≤ ‖(f w)⁻¹‖ := hm (subset_closure h0)
  rw [norm_inv, norm_inv, inv_le_inv₀ (norm_pos_iff.mpr (hn 0 (by simp)))
    (norm_pos_iff.mpr (hn w hw'))] at hmin
  have hc : ‖f 0‖ ≤ 1/100 := by simpa using bound 0 (by simp)
  have he := Complex.norm_exp_sub_one_sub_id_le hw'
  have tri : ‖w‖ ≤ ‖Complex.exp w - 1 - w‖ + ‖f w - (1 - Complex.exp w)‖ + ‖f w‖ := by
    calc
      ‖w‖ = ‖(Complex.exp w - 1 - w) - (f w - (1 - Complex.exp w)) + f w‖ := by
        rw [show (Complex.exp w - 1 - w) - (f w - (1 - Complex.exp w)) + f w = -w by ring,
          norm_neg]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  rw [hw] at he
  linarith [bound w hw']

end DZero

-- DenseAnalytic
namespace DZero
open Filter

private theorem slope_le_one (m : ℕ) : slope m ≤ 1 := by
  have hf : 1 ≤ freq m := by
    unfold freq
    exact one_le_pow₀ (by simp)
  have hp := gap_pos m
  rw [slope, div_le_iff₀ hp, one_mul]
  apply (Real.log_le_sub_one_of_pos (div_pos (freq_pos _) (freq_pos _))).trans
  rw [sub_le_iff_le_add, div_le_iff₀ (freq_pos m)]
  have eq : freq (m+1) = gap m + freq m := by unfold gap; ring
  rw [eq]
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hf)]

theorem term_summable (n : ℕ) (z : ℂ) : Summable (term n z) := by
  apply summable_of_ratio_norm_eventually_le
    (show Real.exp (-1) < 1 by rw [Real.exp_lt_one_iff]; norm_num)
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp (z.re + n + 1))
  filter_upwards [eventually_ge_atTop M] with m hm
  have hx : z.re + n + 1 ≤ Real.log ((m : ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (m : ℝ)+1)).mpr
    have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hl : z.re + 1 ≤ line n m := by
    have hlog := Real.log_nonneg (show 1 ≤ (m : ℝ)+1 by simp)
    have hs := mul_le_mul_of_nonneg_left (slope_le_one m) (Nat.cast_nonneg (α := ℝ) n)
    unfold line
    linarith
  have hg : 1 ≤ gap m := by
    rw [gap_eq]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [norm_step, mul_comm (Real.exp (-1))]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith : z.re - line n m ≤ -1)
    (gap_pos m).le) (by linarith)

private theorem term_deriv (n m : ℕ) (z : ℂ) :
    HasDerivAt (fun y => term n y m) (term (n+1) z m) z := by
  have h := (((hasDerivAt_id' z).const_mul (freq m : ℂ)).sub_const (cost m : ℂ)).cexp
  unfold term
  convert h.const_mul ((freq m : ℂ)^n) using 1
  rw [pow_succ]
  ring

private theorem term_dom (n m : ℕ) {y : ℂ} {b : ℝ} (hy : y.re ≤ b) :
    ‖term n y m‖ ≤ ‖term n (b : ℂ) m‖ := by
  simp only [term, norm_mul, Complex.norm_exp, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hy (freq_pos m).le]

theorem deriv_series (n : ℕ) (z : ℂ) :
    HasDerivAt (series n) (series (n+1) z) z := by
  have hz := Metric.mem_ball_self (x := z) (show (0 : ℝ) < 1 by norm_num)
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun m y => term n y m) (g' := fun m y => term (n+1) y m)
    (term_summable (n+1) ((z.re+1 : ℝ) : ℂ)).norm Metric.isOpen_ball
    (convex_ball z 1).isPreconnected (fun m y _ => term_deriv n m y)
    ?_ hz (term_summable n z) hz
  intro m y hy
  apply term_dom
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h := Complex.re_le_norm (y-z)
  rw [Complex.sub_re] at h
  linarith

end DZero

-- DenseLocal
namespace DZero

theorem close_zero (n m : ℕ) (z : ℂ) (hr : z.re = line n m)
    (phase : Complex.exp ((gap m : ℂ) * (z - (line n m : ℂ))) = -1) :
    ∃ w : ℂ, ‖w‖ ≤ 1 ∧ series n (z + w / (gap m : ℂ)) = 0 := by
  let y (w : ℂ) := z + w / (gap m : ℂ)
  let f (w : ℂ) := series n (y w) / term n (y w) m
  have hg := gap_pos m
  have gn : (gap m : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have df : Differentiable ℂ f := by
    have dy : Differentiable ℂ y := by unfold y; fun_prop
    have ds : Differentiable ℂ (series n) := fun v => (deriv_series n v).differentiableAt
    have dt : Differentiable ℂ (fun w => term n (y w) m) := by unfold term; fun_prop
    exact (ds.comp dy).div dt (fun w => term_ne n (y w) m)
  have bound (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖f w - (1 - Complex.exp w)‖ ≤ 1/100 := by
    have near : |(y w).re - line n m| ≤ 1/gap m := by
      rw [show (y w).re - line n m = (w / (gap m : ℂ)).re by
        rw [show y w = z + w / (gap m : ℂ) from rfl,Complex.add_re,hr]; ring]
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hg.le]
      exact div_le_div_of_nonneg_right hw hg.le
    have ratio : term n (y w) (m+1) = term n (y w) m * (-Complex.exp w) := by
      have e : (gap m : ℂ) * (y w - (line n m : ℂ)) =
          (gap m : ℂ) * (z - (line n m : ℂ)) + w := by
        unfold y
        field_simp
        ring
      rw [term_step,e,Complex.exp_add,phase,neg_one_mul]
    obtain ⟨l,r⟩ := decay n m (y w) near
    have t := tail_bound (term n (y w)) m (term_summable n (y w)) l r
    have small : ‖Complex.exp w‖ ≤ 3 := by
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw)).trans
        (by linarith [Real.exp_one_lt_d9])
    have nz := term_ne n (y w) m
    have eq : f w - (1 - Complex.exp w) =
        (series n (y w) - (term n (y w) m + term n (y w) (m+1))) / term n (y w) m := by
      unfold f
      rw [ratio]
      field_simp
      ring
    rw [eq,norm_div,div_le_iff₀ (norm_pos_iff.mpr nz)]
    have b : ‖term n (y w) (m+1)‖ ≤ ‖term n (y w) m‖ * 3 := by
      rw [ratio,norm_mul,norm_neg]
      exact mul_le_mul_of_nonneg_left small (norm_nonneg _)
    unfold series
    linarith [norm_nonneg (term n (y w) m)]
  obtain ⟨w,hw,hf⟩ := small_zero df bound
  exact ⟨w,hw,(div_eq_zero_iff.mp hf).resolve_right (term_ne _ _ _)⟩

end DZero

-- DenseTrans
namespace DZero

theorem iter (n : ℕ) : iteratedDeriv n (series 0) = series n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun z => (deriv_series n z).deriv

theorem positive_at_zero (n : ℕ) : 0 < (series n 0).re := by
  have h := (term_summable n 0).hasSum
  have g : ∀ i, 0 < (term n 0 i).re := by
    intro i
    have e : term n 0 i = ((freq i ^ n * Real.exp (-cost i) : ℝ) : ℂ) := by
      simp [term]
    rw [e,Complex.ofReal_re]
    exact mul_pos (pow_pos (freq_pos i) _) (Real.exp_pos _)
  have t : HasSum (fun i => (term n 0 i).re) (series n 0).re :=
    Complex.reCLM.hasSum h
  rw [← t.tsum_eq]
  exact t.summable.tsum_pos (fun i => (g i).le) 0 (g 0)

theorem not_poly : ¬ ∃ p : Polynomial ℂ, ∀ z : ℂ, p.eval z = series 0 z := by
  rintro ⟨p,hp⟩
  have e (n : ℕ) : ∀ z, series n z = ((Polynomial.derivative^[n]) p).eval z := by
    induction n with
    | zero => exact fun z => (hp z).symm
    | succ n ih =>
      intro z
      rw [← (deriv_series n z).deriv,funext ih,Function.iterate_succ_apply',Polynomial.deriv]
  have p0 := positive_at_zero (p.natDegree+1)
  rw [e,Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _),
    Polynomial.eval_zero,Complex.zero_re] at p0
  exact (lt_irrefl _ p0)

end DZero
