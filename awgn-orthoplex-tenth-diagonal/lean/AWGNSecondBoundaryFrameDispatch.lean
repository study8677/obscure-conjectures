import AWGNSecondBoundaryPhysicalPrepare

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1200000 in
/-- Route a physically prepared second balance through compactification
with a fourth heavy exterior polar still present. -/
theorem physical_second_boundary_frame_dispatch {m n l k : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (dg : good D) (fg : ∀ i,good (F i))
    (da : ∀ i,D≠A i) (db : D≠B) (fa : ∀ i j,F i≠A j) (fb : ∀ i,F i≠B)
    (og : ∀ i,good (o i))
    (p : Fin l→Fin n) (cover : ∀ i,((∃ j,o i=A j) ∨ o i=B)→∃ j,p j=i)
    (wp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (γ : Nat→Fin 3→R)
    (a b : Nat→R) (K : R) (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t) (aL : RealConverges a 0)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (z : Fin k→Fin (n+3)→R)
    (Rot : FixedOrthogonalMap (n+3)) (rot : ∀ i,Rot.run (W0 i)=basisVec (Fin.castAdd 3 i))
    (eh : ∀ i : Fin n,Rot.run (v (A 0)) (Fin.castAdd 3 i)=0)
    (ep : 0<dot (v (A 0)) (v (A 0)))
    (qh : InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run (v B))) (qp : 0<dot (v B) (v B))
    (xh : InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run (v D))) (xp : 0<dot (v D) (v D))
    (qx : dot (v B) (v D)=0)
    (zh : ∀ i,InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run (z i)))
    (zq : ∀ i,dot (v B) (z i)=0) (zx : ∀ i,dot (v D) (z i)≤0)
    (Re Rq : Nat→Fin (n+3)→R)
    (eL : ∀ j,RealConverges (fun t=>Re t j) (v (A 0) j))
    (qL : ∀ j,RealConverges (fun t=>Rq t j) (v B j))
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (z i j)) :
    let src : Fin 3→CentroidBlock m := Fin.addCases (m:=2) (n:=1) A (fun _=>B)
    let U := fun t=>coordinates (fun i=>Z t (src i)) (γ t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (wp t) (U t)
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    (∀ D,good D→RealConverges (fun t=>b t/inv t D) 0) →
    ω D=0 →
    (∀ t,dot (Re t) (P t)=0) → (∀ t,dot (Rq t) (P t)=0) →
    (∀ t D,good D→(∀ i,D≠A i)→D≠B→dot (U t) (Z t D)≤K ∧
      realAbs (dot (U t) (Z t D)-dot (P t) (Z t D))≤a t*(K-dot (U t) (Z t D))) →
    (∀ t i,(∀ j,o i≠A j)→o i≠B→realAbs (dot (W t i) (P t))≤b t*(K-dot (U t) (Z t (o i)))) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ((∃ C : Fin (k+1)→Fin (k+1)→R,(∀ i j,0≤C i j) ∧
        (∀ i j,i≠j→RealConverges (fun t=>dot (Fin.cases (U (σ t)) (fun i=>Z (σ t) (F i)) i)
          (Fin.cases (U (σ t)) (fun i=>Z (σ t) (F i)) j)) (C i j))) ∨
       ∃ c:R,0<c ∧
         let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
         RealConverges w 0 ∧ (∀ j,RealConverges (fun t=>w t*P (σ t) j) (-(c*v D j))) ∧
         ∀ i,z i=(fun _=>0)) := by
  intro src U P inv invL normL bL wz ez qz scores rows
  let own := fun i=>((∃ j,o i=A j) ∨ o i=B)
  have outA (i : Fin n) (no : ¬own i) (j : Fin 2) : o i≠A j := fun e=>no (Or.inl ⟨j,e⟩)
  have outB (i : Fin n) (no : ¬own i) : o i≠B := fun e=>no (Or.inr e)
  have owned t i (yes : own i) : dot (W t i) (P t)=0 := by
    obtain ⟨j,rfl⟩ := cover i yes
    exact orthogonal_residual_spec (fun i=>W t (p i)) (wp t) _ j
  have uL := invL D dg
  rw [wz] at uL
  exact second_macro_exterior_polar_compact U P Re Rq (fun t=>Z t D) (fun t i=>Z t (F i))
    W (fun t i=>Z t (o i)) W0 (fun i=>v (o i)) (fun t i=>inv t (o i)) (fun i=>ω (o i))
    a b (fun t=>inv t D) K own Rot (v (A 0)) (v B) (v D) z rot WL aL a0 b0 owned
    (fun t i _=>compact_weight_positive _ _) (fun i _=>invL _ (og i)) (fun i _=>bL _ (og i))
    (fun i _ j=>normL _ (og i) j)
    (fun t i no=>(scores t _ (og i) (outA i no) (outB i no)).1)
    (fun t i no=>(scores t _ (og i) (outA i no) (outB i no)).2)
    (fun t i no=>rows t i (outA i no) (outB i no))
    eL ez qL qz eh ep qh qp xh xp qx zh zq zx
    (fun t=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)) uL (normL _ dg) fL
    (fun t=>(scores t D dg da db).1) (fun t=>(scores t D dg da db).2)
    (fun t i=>(scores t _ (fg i) (fa i) (fb i)).1) (fun t i=>(scores t _ (fg i) (fa i) (fb i)).2)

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
