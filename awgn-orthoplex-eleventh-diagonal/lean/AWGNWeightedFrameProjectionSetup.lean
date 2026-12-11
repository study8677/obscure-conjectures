import AWGNWeightedFrameProjectionModel

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (IndexedRank OriginData orthogBlocks dot CoordinateIndependent coordinates finSum countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

noncomputable def centroidCodeScaled {m d : Nat} (X : Nat→Fin m→Fin d→R)
    (T : Nat→R) (t : Nat) (B : CentroidBlock m) : Fin d→R :=
  fun j=>T t*B.center X t j

/-- Uniformly indexed projection data on every sufficiently late code:
all certified matrices and profiles are for the actual original sites. -/
theorem actual_centroid_frame_projection_setup {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (K : R) (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K) :
    let Lr := centroid_row_labels (centroidBlocks C)
    let b : Fin Lr.length→CentroidBlock m := fun i=>(Lr.get i).1
    let z := centroidCodeScaled X T
    let S := fun t i=>centroidRawProfile (z t (b i))
    ∃ (e : Nat→Fin Lr.length→Fin d→R) (A G : R),0<A ∧ 0<G ∧
      (∀ i,RealConverges (fun t=>((1:R)/T t)*S t i) 0) ∧
      (∀ i j,∃ u,RealConverges (fun t=>e t i j) u) ∧
      ∃ N,∀ t,N≤t→
        let gap := fun B D=>K-dot (z t B) (z t D)
        let a := A/T t
        let g := G/(T t*T t)
        (∀ i B,B∈centroidBlocks C→b i=B→dot (e t i) (z t B)=0) ∧
        (∀ i B,B∈centroidBlocks C→b i≠B→realAbs (dot (e t i) (z t B))≤a*gap (b i) B) ∧
        (∀ i j,b i≠b j→realAbs (axisDefect (e t) i j)≤g*gap (b i) (b j)) ∧
        (∀ i j,b i=b j→axisDefect (e t) i j=0) ∧
        ((g*(K+1))*finSum (fun i=>S t i*S t i)≤1/2) ∧
        (∀ i j,realAbs (axisDefect (e t) i j)≤(g*(K+1))*S t i*S t j) ∧
        (∀ i B,B∈centroidBlocks C→
          realAbs (dot (z t B) (e t i))≤(a*(K+1))*centroidRawProfile (z t B)*S t i) ∧
        CoordinateIndependent (e t) := by
  intro Lr b z S
  obtain ⟨c,c0,A,G,a0,g0,hc,N,H⟩ := assembled_centroid_frame_sharp_budgets C hfull reg ho
    X hX T K ht cap
  let e := fun t (i : Fin Lr.length)=>centroidFrameRow X c t (Lr.get i)
  have bm (i : Fin Lr.length) : b i∈centroidBlocks C :=
    (centroid_row_labels_mem_iff _ _).mp (Lr.get_mem i)
  have vanish (i : Fin Lr.length) : RealConverges (fun t=>((1:R)/T t)*S t i) 0 :=
    normalized_row_owner_profile_vanishes C X hX T ht hT (b i) (bm i)
  have small := frame_row_scaled_profile_square_vanishes S T (G*(K+1)) ht vanish
  have eq : (fun t=>(G*(K+1)/(T t*T t))*finSum (fun i=>S t i*S t i))=
      (fun t=>((G/(T t*T t))*(K+1))*finSum (fun i=>S t i*S t i)) := by
    funext t
    grind only
  rw [eq] at small
  obtain ⟨J,hJ⟩ := small (1/2) (by grind)
  have normtail i j : ∃ u,RealConverges (fun t=>e t i j) u := by
    let B := b i
    let D := fun t=>affineDifferences (B.points X t)
    let D0 := affineDifferences (fun l=>V (B.ix l))
    let u := coordinates D0 (c0 B (Lr.get i).2)
    have hs l j : RealConverges (fun t=>D t l j) (D0 l j) :=
      limit_sub _ _ _ _ (hX (B.ix l.succ) j) (hX (B.ix 0) j)
    exact ⟨u j,moving_coordinates_limit_aux D D0 (fun t=>c B t (Lr.get i).2)
      (c0 B (Lr.get i).2) hs (hc B (bm i) (Lr.get i).2) j⟩
  refine ⟨e,A,G,a0,g0,vanish,normtail,N+J,fun t nt=>?_⟩
  let a := A/T t
  let g := G/(T t*T t)
  let E := fun B D=>K-dot (z t B) (z t D)
  have ha : 0≤a := frame_div_nonnegative _ _ (le_of_lt a0) (ht t)
  have hg : 0≤g := frame_div_nonnegative _ _ (le_of_lt g0) (AwgnFieldToolkit.mul_pos (ht t) (ht t))
  have Q := H t (by omega)
  change (∀ i,dot (e t i) (e t i)=1) ∧
    (∀ i B,B∈centroidBlocks C→b i=B→dot (e t i) (z t B)=0) ∧
    (∀ i j,b i=b j→i≠j→dot (e t i) (e t j)=0) ∧
    (∀ i B,B∈centroidBlocks C→b i≠B→realAbs (dot (e t i) (z t B))≤a*E (b i) B) ∧
    (∀ i j,b i≠b j→realAbs (dot (e t i) (e t j))≤g*E (b i) (b j)) at Q
  obtain ⟨diag,own,so,mix,cross⟩ := Q
  obtain ⟨cg,cm⟩ := assembled_coarse_frame_profile b (e t) (z t) K a g hk ha hg
    (fun B=>B∈centroidBlocks C) diag so cross own mix
  have cs : (g*(K+1))*finSum (fun i=>S t i*S t i)≤1/2 := by
    have H := (hJ t (by omega)).1
    change (g*(K+1))*finSum (fun i=>S t i*S t i)-0<1/2 at H
    grind only
  have cc i j (ne : b i≠b j) : realAbs (axisDefect (e t) i j)≤g*E (b i) (b j) := by
    have point : i≠j := fun H=>ne (congrArg b H)
    have F := cross i j ne
    have G := realAbs_bounds (dot (e t i) (e t j))
    unfold axisDefect
    rw [ite_eq_right point]
    apply multiscale_abs_of_box
    constructor <;> grind only
  have ss i j (be : b i=b j) : axisDefect (e t) i j=0 := by
    by_cases ne : i=j
    · subst j
      unfold axisDefect
      rw [ite_eq_left rfl,diag]
      grind only
    · unfold axisDefect
      rw [ite_eq_right ne,so i j be ne]
      grind only
  have dg : 0≤g*(K+1) := mul_nonneg hg (by grind only)
  exact ⟨own,mix,cc,ss,cs,cg,cm,
    axis_independence_from_small_profile (e t) (S t) (g*(K+1)) dg
      (fun _=>centroid_raw_profile_nonneg _) cs cg⟩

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
