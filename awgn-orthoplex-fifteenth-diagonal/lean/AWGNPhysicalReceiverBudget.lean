import AWGNPhysicalWeightedTargetRows
import AWGNMultiscaleDeficitLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_nonneg finSum_le finSum_scale)

theorem row_error_three_blocks {a b f : Nat}
    (NA : Fin a→R) (NB : Fin b→R) (NF : Fin f→R)
    (α : Fin a→R) (deficit : Fin a→R)
    (gA uA : Fin a→R) (gB uB : Fin b→R) (gF uF : Fin f→R)
    (s P H LA M : R)
    (hs : 0≤s) (hP : 0≤P) (hH : 0≤H)
    (hdef : ∀ i,0≤deficit i)
    (hbal : ∀ i,NA i≤LA*α i)
    (hgA : ∀ i,realAbs (gA i)≤P*s*NA i) (huA : ∀ i,realAbs (uA i)≤s*deficit i)
    (huB : ∀ j,realAbs (uB j)≤H*s*NB j)
    (hgF : ∀ j,realAbs (gF j)≤P*s*NF j) (huF : ∀ j,realAbs (uF j)≤H*s*NF j)
    (boundB : weightedMagnitude NB gB≤M) :
    realAbs (finSum (fun i=>gA i*uA i)+finSum (fun j=>gB j*uB j)+finSum (fun k=>gF k*uF k))≤
      P*s*s*LA*finSum (fun i=>α i*deficit i)+H*s*M+P*H*s*s*finSum (fun k=>NF k*NF k) := by
  have A := profile_source_dot_bound NA α deficit gA uA P s LA hdef hP hs hbal hgA huA
  have B := multiscale_target_dot_budget NB gB uB M (H*s) (AwgnFieldToolkit.mul_nonneg hH hs) huB boundB
  have F := profile_finite_dot_bound NF gF uF P H s hgF huF
  have XA := realAbs_bounds (finSum (fun i=>gA i*uA i))
  have XB := realAbs_bounds (finSum (fun j=>gB j*uB j))
  have XF := realAbs_bounds (finSum (fun i=>gF i*uF i))
  exact multiscale_abs_of_box _ _ ⟨by grind,by grind⟩

/-- The same target-row estimate controls correction against any site outside
the source group. The finite receiver can be in the third block. -/
theorem physical_receiver_projection_budget {a b f d : Nat}
    (x y : Fin ((a+b)+f)→Fin d→R) (T K s LA LB : R)
    (ht : 0<T) (hk : 0≤K) (hs : s=1/T) (hLA : 0≤LA)
    (hu : ∀ i,dot (x i) (x i)=1 ∧ dot (y i) (y i)=1)
    (cap : ∀ i j,i≠j→
      (T*T)*dot (x i) (x j)≤K ∧ (T*T)*dot (x i) (y j)≤K ∧
      (T*T)*dot (y i) (x j)≤K ∧ (T*T)*dot (y i) (y j)≤K)
    (α : Fin a→R) (β : Fin b→R) (hα : ∀ i,0≤α i) (hm : finSum α=1)
    (j : Fin ((a+b)+f)) (ne : ∀ i : Fin a,triA i≠j)
    (hind : AwgnFieldProjection.CoordinateIndependent (physicalAxis x y)) :
    let X := scaledCenter x y T
    let V := physicalAxis x y
    let N := siteProfile X
    let C := K+1
    let A := coordinates (fun i=>X (triA i)) α
    let P := 2*C*finSum (fun i=>α i*N (triA i))
    let E := finSum (fun j=>β j*finSum (fun i=>α i*(K-dot (X (triA i)) (X (triB j)))))
    let SB := finSum (fun j : Fin b=>N (triB j)*N (triB j))
    let SF := finSum (fun l : Fin f=>N (triF l)*N (triF l))
    let W := dot (orthogonalResidual V hind A) (orthogonalResidual V hind (X j))
    let U := dot A (X j)
    (∀ i,N (triA i)≤LA*α i)→(∀ j,N (triB j)≤LB*β j)→
    (C*s*s)*finSum (fun i=>N i*N i)≤1/2→
    U≤K ∧ realAbs (U-W)≤ P*s*s*LA*(K-U)+
      (C*N j)*s*(2*((s+P*s*s*s*LA)*LB*E+(C*P*s*s*s*SF)*SB))+
      P*(C*N j)*s*s*SF := by
  intro X V N C A P E SB SF W U balA balB small
  have s0 : 0≤s := by rw [hs]; exact AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ ht)
  have C0 : 0≤C := by dsimp [C];grind
  have n0 i : 0≤N i := by have F:=site_profile_ge_one X i;grind
  have p0 : 0≤P := by
    unfold P
    exact AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (by grind) C0)
      (finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα i) (n0 _)))
  obtain ⟨h,hg,hB⟩ := physical_weighted_target_rows x y T K s LA LB ht hk hs hLA hu cap α β hα
    balA balB small
  let g := projectionCoefficients V hind A
  let u := fun l=>dot (X j) (V l)
  let e := fun i=>K-dot (X (triA i)) (X j)
  have hgg l : realAbs (g l)≤P*s*N l := hg l
  have hBB : weightedMagnitude (fun j : Fin b=>N (triB j)) (fun j=>g (triB j))≤
      2*((s+P*s*s*s*LA)*LB*E+(C*P*s*s*s*SF)*SB) := hB
  have e0 i : 0≤e i := by
    obtain ⟨a,b,c,d⟩ := cap (triA i) j (ne i)
    exact (physical_pair_sharp_box x y T K a b c d).1
  have hU : finSum (fun i=>α i*e i)=K-U := by
    have H : (fun i=>α i*e i)=(fun i=>K*α i-α i*dot (X j) (X (triA i))) := by
      funext i
      unfold e
      rw [dot_comm (X j) (X (triA i))]
      grind
    rw [H,AwgnFieldProjection.finSum_sub,finSum_scale,hm]
    change _=K-dot A (X j)
    rw [dot_comm A,dot_coordinates]
    grind
  have a0 : 0≤K-U := by
    rw [←hU]
    exact finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα i) (e0 i))
  refine ⟨by grind,?_⟩
  have sua i : realAbs (u (triA i))≤s*e i := by
    obtain ⟨a,b,c,d⟩ := cap j (triA i) (Ne.symm (ne i))
    have H := (physical_pair_sharp_box x y T K a b c d).2.1
    change realAbs (T*u (triA i))≤K-dot (X j) (X (triA i)) at H
    rw [dot_comm (X j)] at H
    have G := abs_bound_from_positive_scale _ _ _ ht H
    change realAbs (u (triA i))≤e i/T at G
    have eq : e i/T=s*e i := by
      have Ec := AwgnFieldToolkit.div_mul_cancel (a:=e i) (show T≠0 by grind)
      have Kk : (e i/T-s*e i)*T=0 := by
        rw [hs]
        have J := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show T≠0 by grind)
        grind
      grind
    rwa [eq] at G
  obtain ⟨_,av⟩ := physical_pair_matrix_profiles x y T K ht hk hu cap
  have su l : realAbs (u l)≤(C*N j)*s*N l := by
    have H := av j l
    change realAbs (u l)≤((K+1)/T)*N j*N l at H
    have F : (K+1)/T=C*s := by rw [hs];dsimp [C];grind
    rw [F] at H
    have E : (C*s)*N j*N l=(C*N j)*s*N l := by grind
    rwa [E] at H
  have G := row_error_three_blocks (fun i=>N (triA i)) (fun j=>N (triB j)) (fun k=>N (triF k))
    α e (fun i=>g (triA i)) (fun i=>u (triA i)) (fun j=>g (triB j)) (fun j=>u (triB j))
    (fun k=>g (triF k)) (fun k=>u (triF k)) s P (C*N j) LA _ s0 p0
    (AwgnFieldToolkit.mul_nonneg C0 (n0 j)) e0 balA (fun i=>hgg _) sua (fun j=>su _)
    (fun k=>hgg _) (fun k=>su _) hBB
  rw [hU] at G
  change realAbs (dot A (X j)-dot (orthogonalResidual V hind A) (orthogonalResidual V hind (X j)))≤_
  rw [projection_as_pair_score_correction,finSum_three_blocks]
  exact G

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
