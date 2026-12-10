import AWGNUpperEnergyCounting

namespace AwgnCompletion
local notation "R" => RatCompletion

noncomputable def cubeScale (n : Nat) : R := (n:R)*(n:R)*(n:R)

theorem cube_scale_mono {n m : Nat} (h : n≤m) : cubeScale n≤cubeScale m := by
  have H := nat_real_le h
  have n0 := nat_real_nonnegative n
  have m0 := nat_real_nonnegative m
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H n0
  have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H m0
  have P : (n:R)*(n:R)≤(m:R)*(m:R) := by grind
  have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_right P n0
  have W := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (AwgnFieldToolkit.mul_nonneg m0 m0)
  dsimp [cubeScale]
  grind

theorem cube_scale_ge_nat (n : Nat) (h : 1≤n) : (n:R)≤cubeScale n := by
  have H := nat_real_le h
  have N := nat_real_nonnegative n
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H N
  have K := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H (AwgnFieldToolkit.mul_nonneg N N)
  dsimp [cubeScale]
  grind

theorem cube_bracket (t : R) (ht : 0≤t) : ∃ n:Nat, cubeScale n≤t ∧ t<cubeScale (n+1) := by
  obtain ⟨N,H⟩ := natural_strictly_above_real t
  have N1 : 1≤N := by
    by_cases hn : N=0
    · subst N
      change t<(0:R) at H
      grind
    · omega
  have U : t<cubeScale N := by have J:=cube_scale_ge_nat N N1;grind
  clear H N1
  induction N with
  | zero =>
    change t<(0:R)*(0:R)*(0:R) at U
    grind
  | succ N ih =>
    by_cases h : t<cubeScale N
    · exact ih h
    · exact ⟨N,by grind,U⟩

theorem cube_bracket_index_large {t : R} {N n : Nat}
    (h : cubeScale N≤t) (h' : t<cubeScale (n+1)) : N≤n := by
  by_cases H : N≤n
  · exact H
  · have S := cube_scale_mono (show n+1≤N by omega)
    grind

theorem reciprocal_square_scale_bounds {n g : Nat} (hn : 8≤n) (h3 : g≤3)
    (s : R) (hL : cubeScale n≤s) (hU : s≤cubeScale (n+1)) :
    let x : R := (n:R)
    let a : R := 1/(x*x)
    0<a ∧ a≤1/64 ∧ x≤s*a ∧ (s*(4*(g:R)*a*a))*x≤96 := by
  intro x a
  have hn8 : (8:R)≤(n:R) := nat_real_le hn
  have hx : 0<x := by dsimp [x];grind
  have hP := AwgnFieldToolkit.mul_pos hx hx
  have a0 : 0<a := inverse_positive_of_positive _ hP
  have ae : a*(x*x)=1 := AwgnFieldToolkit.div_mul_cancel (by grind)
  have x2 : 64≤x*x := by
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show 8≤x from hn8) (AwgnFieldToolkit.le_of_lt hx)
    have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show 8≤x from hn8) (show (0:R)≤8 by grind)
    grind
  have aSmall : a≤1/64 := by
    have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_left x2 (AwgnFieldToolkit.le_of_lt a0)
    grind
  have lower : x≤s*a := by
    have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hL (AwgnFieldToolkit.le_of_lt a0)
    change x*x*x*a≤s*a at J
    have Q : x*x*x*a=x := by calc
       _ = (a*(x*x))*x := by grind
       _ = _ := by rw [ae]; grind
    rwa [Q] at J
  have hU' : s≤(x+1)*(x+1)*(x+1) := by
    unfold cubeScale at hU
    rw [natr_add n 1] at hU
    exact hU
  have b : x+1≤2*x := by have J : (8:R)≤x := hn8;grind
  have y0 : 0≤x+1 := by grind
  have a00 := AwgnFieldToolkit.le_of_lt a0
  have h8 : s≤8*(x*x*x) := by
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_right b y0
    have I := AwgnFieldToolkit.mul_le_mul_of_nonneg_left b (show 0≤2*x by grind)
    have N : (x+1)*(x+1)≤(2*x)*(2*x) := by grind
    have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right N y0
    have O := AwgnFieldToolkit.mul_le_mul_of_nonneg_left b (show 0≤(2*x)*(2*x) by
      exact AwgnFieldToolkit.mul_nonneg (by grind) (by grind))
    grind
  have factor : 0≤a*a*x := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg a00 a00)
    (AwgnFieldToolkit.le_of_lt hx)
  have c := AwgnFieldToolkit.mul_le_mul_of_nonneg_right h8 factor
  have E : (8*(x*x*x))*(a*a*x)=8 := by
    calc
      _ = 8*((a*(x*x))*(a*(x*x))) := by grind
      _ = _ := by rw [ae];grind
  rw [E] at c
  have g0 := nat_real_nonnegative g
  have g3 : (g:R)≤(3:R) := nat_real_le h3
  have Z := AwgnFieldToolkit.mul_le_mul_of_nonneg_left c (show 0≤4*(g:R) by grind)
  refine ⟨a0,aSmall,lower,?_⟩
  grind

theorem square_free_upper_uniform_budget (k g : Nat) (g1 : 1≤g) (g3 : g≤3)
    (ε : R) (hε : 0<ε) :
    ∃ A:R,0<A ∧ ∀ s:R,A≤s→
      ∃ X : Fin ((k+k)+g)→Fin (k+g)→R, (∀ i,AwgnFieldProjection.dot (X i) (X i)=1) ∧
        orderedTangentEnergy realExp s X≤4*((k:R)*(k:R)-(k:R))+ε := by
  let T : R := 4*((k:R)*(k:R)-(k:R))
  let m := (k+k)+g
  let B : R := T+((m:R)*(m:R))
  have T0 : 0≤T := by
    by_cases h : k=0
    · subst k
      dsimp [T]
      grind
    · have H : (1:R)≤(k:R) := nat_real_le (show 1≤k by omega)
      have L := AwgnFieldToolkit.mul_nonneg (show 0≤(k:R) by grind) (show 0≤(k:R)-1 by grind)
      dsimp [T]
      grind
  have B0 : 0≤B := by
    have M := nat_real_nonnegative m
    have J := AwgnFieldToolkit.mul_nonneg M M
    dsimp [B]
    grind
  let δ : R := ε/(B+1)
  have de : δ*(B+1)=ε := AwgnFieldToolkit.div_mul_cancel (by grind)
  have hd : 0<δ := by
    have H := AwgnFieldToolkit.mul_pos hε (inverse_positive_of_positive (B+1) (by grind))
    dsimp [δ]
    grind
  let A := 96*(1+δ)/δ
  have Ae : A*δ=96*(1+δ) := AwgnFieldToolkit.div_mul_cancel (by grind)
  have A0 : 0≤A := le_div_of_mul_le _ _ _ hd (by grind)
  obtain ⟨N,hN⟩ := natural_strictly_above_real (8+A)
  have N8 : 8≤N := by
    by_cases h : 8≤N
    · exact h
    · have H : (N:R)≤(8:R) := nat_real_le (m:=N) (n:=8) (by omega)
      grind
  have hNS : 0<cubeScale N := by
    have H : (8:R)≤(N:R) := nat_real_le N8
    have J := cube_scale_ge_nat N (by omega)
    grind
  refine ⟨cubeScale N,hNS,fun s hS=>?_⟩
  have s0 : 0<s := by grind
  obtain ⟨n,ns,sm⟩ := cube_bracket s (AwgnFieldToolkit.le_of_lt s0)
  have nN := cube_bracket_index_large hS sm
  have n8 : 8≤n := by omega
  let x : R := (n:R)
  let a : R := 1/(x*x)
  obtain ⟨ha,aSmall,lower,hi⟩ := reciprocal_square_scale_bounds n8 g3 s ns (AwgnFieldToolkit.le_of_lt sm)
  have H : A≤x := by
    have I := nat_real_le nN
    dsimp [x]
    grind
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H (AwgnFieldToolkit.le_of_lt hd)
  rw [Ae] at J
  have x0 : 0<x := by have H : (8:R)≤(n:R) := nat_real_le n8;dsimp [x];grind
  have E1 : (1+δ)*(s*(4*(g:R)*a*a))≤δ := by
    apply divide_comparison_positive x _ _ x0
    have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hi (show 0≤1+δ by grind)
    change (s*(4*(g:R)*a*a))*x≤96 at hi
    grind
  have E2 : 1≤δ*(1+s*a/2) := by
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left lower (AwgnFieldToolkit.le_of_lt hd)
    change x≤s*a at lower
    grind
  refine ⟨squareFreeUpperCode k g a,square_free_upper_code_unit k g a,?_⟩
  have U := upper_energy_count_bound k g g1 g3 a s δ ha s0 aSmall hd E1 E2
  change orderedTangentEnergy realExp s (squareFreeUpperCode k g a)≤(1+δ)*T+(m:R)*(m:R)*δ at U
  dsimp only [B] at de
  change orderedTangentEnergy realExp s (squareFreeUpperCode k g a)≤T+ε
  grind

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
