import AWGNPhysicalMixedGroupBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum finSum_nonneg)

theorem physical_weighted_target_rows {a b f d : Nat}
    (x y : Fin ((a+b)+f)→Fin d→R) (T K s LA LB : R)
    (ht : 0<T) (hk : 0≤K) (hs : s=1/T) (hLA : 0≤LA)
    (hu : ∀ i,dot (x i) (x i)=1 ∧ dot (y i) (y i)=1)
    (cap : ∀ i j,i≠j→
      (T*T)*dot (x i) (x j)≤K ∧ (T*T)*dot (x i) (y j)≤K ∧
      (T*T)*dot (y i) (x j)≤K ∧ (T*T)*dot (y i) (y j)≤K)
    (α : Fin a→R) (β : Fin b→R) (hα : ∀ i,0≤α i) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    let N := siteProfile X
    let C := K+1
    let A := coordinates (fun i=>X (triA i)) α
    let P := 2*C*finSum (fun i=>α i*N (triA i))
    let E := finSum (fun j=>β j*finSum (fun i=>α i*(K-dot (X (triA i)) (X (triB j)))))
    let SB := finSum (fun j : Fin b=>N (triB j)*N (triB j))
    let SF := finSum (fun l : Fin f=>N (triF l)*N (triF l))
    (∀ i,N (triA i)≤LA*α i)→(∀ j,N (triB j)≤LB*β j)→
    (C*s*s)*finSum (fun i=>N i*N i)≤1/2→
    ∃ h : AwgnFieldProjection.CoordinateIndependent V,
      let g := projectionCoefficients V h A
      (∀ l,realAbs (g l)≤P*s*N l) ∧
      weightedMagnitude (fun j : Fin b=>N (triB j)) (fun j=>g (triB j))≤
        2*((s+P*s*s*s*LA)*LB*E+(C*P*s*s*s*SF)*SB) := by
  intro X V N C A P E SB SF balA balB small
  have s0 : 0≤s := by rw [hs]; exact AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ ht)
  have C0 : 0≤C := by dsimp [C];grind
  have cs : 0≤C*s := AwgnFieldToolkit.mul_nonneg C0 s0
  have css : 0≤C*s*s := AwgnFieldToolkit.mul_nonneg cs s0
  have n0 i : 0≤N i := by have F := site_profile_ge_one X i; grind
  obtain ⟨aH,av⟩ := physical_pair_matrix_profiles x y T K ht hk hu cap
  have Gs : (K+1)/T=C*s := by
    have J := AwgnFieldToolkit.div_mul_cancel (a:=K+1) (show T≠0 by grind)
    dsimp [C]
    have U : ((K+1)/T-(K+1)*s)*T=0 := by grind
    grind
  have Gss : (K+1)/(T*T)=C*s*s := by
    have J := AwgnFieldToolkit.div_mul_cancel (a:=K+1) (show T*T≠0 by
      have P := AwgnFieldToolkit.mul_pos ht ht; grind)
    dsimp [C]
    have U : ((K+1)/(T*T)-(K+1)*s*s)*(T*T)=0 := by grind
    grind
  have GH i j : realAbs (axisDefect V i j)≤(C*s*s)*N i*N j := by
    have L := aH i j
    change realAbs (axisDefect V i j)≤((K+1)/(T*T))*N i*N j at L
    rwa [Gss] at L
  have GV i j : realAbs (dot (X i) (V j))≤(C*s)*N i*N j := by
    have L := av i j
    change realAbs (dot (X i) (V j))≤((K+1)/T)*N i*N j at L
    rwa [Gs] at L
  let h := axis_independence_from_small_profile V N (C*s*s) css n0 small GH
  let g := projectionCoefficients V h A
  let rhs := fun k=>dot A (V k)
  let D := fun (i : Fin a) (j : Fin b)=>K-dot (X (triA i)) (X (triB j))
  have D0 i j : 0≤D i j := by
    obtain ⟨e,f,g,h⟩ := cap (triA i) (triB j) (triA_ne_triB i j)
    exact (physical_pair_sharp_box x y T K e f g h).1
  have p0 : 0≤P := by
    have H := finSum_nonneg (fun i=>α i*N (triA i)) (fun i=>AwgnFieldToolkit.mul_nonneg (hα i) (n0 _))
    dsimp [P]
    have P' := AwgnFieldToolkit.mul_nonneg C0 H
    grind
  have G (l : Fin ((a+b)+f)) : realAbs (g l)≤P*s*N l := by
    have E := (weighted_source_profile V h (fun i=>X (triA i)) α
      (fun i=>N (triA i)) N (C*s) (C*s*s) cs css hα (fun i=>n0 _) n0 GH small
      (fun i j=>GV (triA i) j) l).2
    change realAbs (g l)≤_ at E
    dsimp [P]
    have A : 2*(C*s*finSum (fun i=>α i*N (triA i)))*N l=
       2*C*(finSum (fun i=>α i*N (triA i)))*s*N l := by grind
    rwa [A] at E
  have RF j : realAbs (rhs (triB j))≤s*finSum (fun i=>α i*D i j) :=
    physical_weighted_cross_axis_slack x y T K ht s hs cap triA (triB j)
      (fun i=>triA_ne_triB i j) α hα
  have BA j i : realAbs (axisDefect V (triB j) (triA i))≤s*s*D i j := by
    have H := physical_axis_cross_defect_slack x y T K ht s hs cap (triB j) (triA i)
      (Ne.symm (triA_ne_triB i j))
    change realAbs (axisDefect V (triB j) (triA i))≤s*s*(K-dot (X (triB j)) (X (triA i))) at H
    rwa [dot_comm (X (triB j)) (X (triA i))] at H
  have rows j := projection_as_gram_solve V h A (triB j)
  simp only [finSum_three_blocks] at rows
  have rowBounds := mixed_target_row_of_block_equation
    (fun i=>N (triA i)) (fun j=>N (triB j)) (fun k=>N (triF k))
    α D (fun i=>g (triA i)) (fun j=>g (triB j)) (fun j=>rhs (triB j)) (fun k=>g (triF k))
    (fun j i=>axisDefect V (triB j) (triA i)) (fun j i=>axisDefect V (triB j) (triB i))
    (fun j i=>axisDefect V (triB j) (triF i)) s P C LA s0 p0 balA D0
    (fun i=>G _) (fun i=>G _) BA (fun j i=>GH _ _) (fun j i=>GH _ _) RF
    (fun j=>by
      have H := rows j
      change g (triB j)=_ at H
      grind)
  have smallB : (C*s*s)*SB≤1/2 := by
    rw [finSum_three_blocks] at small
    have HA := finSum_nonneg (fun i=>N (triA i)*N (triA i)) (fun i=>AwgnFieldToolkit.mul_nonneg (n0 _) (n0 _))
    have HF := finSum_nonneg (fun i=>N (triF i)*N (triF i)) (fun i=>AwgnFieldToolkit.mul_nonneg (n0 _) (n0 _))
    have Qs := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
      (show SB≤(finSum (fun i=>N (triA i)*N (triA i))+SB)+SF by dsimp [SF];grind) css
    dsimp [SB,SF] at *
    grind
  have Dbar j : 0≤finSum (fun i=>α i*D i j) :=
    finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα i) (D0 i j))
  have pp := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg p0 s0) s0) s0) hLA
  have an : 0≤s+P*s*s*s*LA := by grind
  have J := multiscale_target_group_budget (fun j=>N (triB j)) β
    (fun j=>finSum (fun i=>α i*D i j)) (fun j=>g (triB j))
    (s+P*s*s*s*LA) (C*P*s*s*s*SF) (C*s*s) LB (fun _=>n0 _) Dbar an css
    balB smallB rowBounds
  exact ⟨h,G,J.1⟩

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
