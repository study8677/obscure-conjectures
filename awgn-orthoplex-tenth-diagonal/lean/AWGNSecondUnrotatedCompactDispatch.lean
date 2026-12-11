import AWGNSecondBalanceLineSelector
import AWGNSecondTwoReferenceCompactDispatch
import AWGNOppositeProjectionPreparation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1300000 in
theorem second_line_dispatch_in_unrotated_frame {n k : Nat}
    (U P Rm Rn : Nat→Fin (n+3)→R) (F : Nat→Fin k→Fin (n+3)→R)
    (W Y : Nat→Fin n→Fin (n+3)→R)
    (b a : Nat→R) (g : Nat→Fin n→R) (K : R)
    (e q : Fin (n+3)→R) (z : Fin k→Fin (n+3)→R)
    (Y0 : Fin n→Fin (n+3)→R) (g0 : Fin n→R)
    (own : Fin n→Prop)
    (al : RealConverges a 0) (bn : ∀ t,0≤b t) (a0 : ∀ t,0≤a t)
    (W0 : Fin n→Fin (n+3)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Wu : ∀ i,dot (W0 i) (W0 i)=1) (Wo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (own0 : ∀ t i,own i→dot (W t i) (P t)=0)
    (gp : ∀ t i,¬own i→0<g t i)
    (gl : ∀ i,¬own i→RealConverges (fun t=>g t i) (g0 i))
    (bl : ∀ i,¬own i→RealConverges (fun t=>b t/g t i) 0)
    (YL : ∀ i,¬own i→∀ j,RealConverges (fun t=>g t i*Y t i j) (Y0 i j))
    (cap : ∀ t i,¬own i→dot (U t) (Y t i)≤K)
    (err : ∀ t i,¬own i→realAbs (dot (U t) (Y t i)-dot (P t) (Y t i))≤
       a t*(K-dot (U t) (Y t i)))
    (axis : ∀ t i,¬own i→realAbs (dot (W t i) (P t))≤b t*(K-dot (U t) (Y t i)))
    (RmL : ∀ j,RealConverges (fun t=>Rm t j) (e j))
    (pb : ∀ t,dot (Rm t) (P t)=0)
    (RnL : ∀ j,RealConverges (fun t=>Rn t j) (q j))
    (qb : ∀ t,dot (Rn t) (P t)=0)
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (eh : ∀ i,dot (W0 i) e=0) (ep : 0<dot e e)
    (qh : ∀ i,dot (W0 i) q=0) (qp : 0<dot q q) (eq : dot e q=0)
    (zh : ∀ i j,dot (W0 j) (z i)=0) (ez : ∀ i,dot e (z i)=0)
    (qz : ∀ i,dot q (z i)=0)
    (F_cap : ∀ t i,dot (U t) (F t i)≤K)
    (F_err : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (F t i))≤a t*(K-dot (U t) (F t i))) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      MixedMacroLimitEdges (fun t=>U (σ t)) (fun t=>F (σ t)) := by
  obtain ⟨Rot,hr⟩ := orthonormal_axes_can_be_canonical W0 Wu Wo
  let rot := Rot.run
  have gw (y : Fin (n+3)→R) (h : ∀ i,dot (W0 i) y=0) (i : Fin n) :
      rot y (Fin.castAdd 3 i)=0 := by
    have T := Rot.dot_preserve (W0 i) y
    rw [hr,dot_comm (basisVec _),basis_dot,h] at T
    exact T
  have lrot (x : Nat→Fin (n+3)→R) (u : Nat→R) (v : Fin (n+3)→R)
      (h : ∀ j,RealConverges (fun t=>u t*x t j) (v j)) (i : Fin (n+3)) :
      RealConverges (fun t=>u t*rot (x t) i) (rot v i) := by
    have P := Rot.preserves_limits _ _ h i
    have Eq : (fun t=>Rot.run (fun j=>u t*x t j) i)=(fun t=>u t*Rot.run (x t) i) := by
      funext t;rw [fixed_orthogonal_map_scale]
    rwa [Eq] at P
  obtain ⟨σ,hσ,H⟩ := second_two_reference_compact_dispatch
    (fun t=>rot (U t)) (fun t=>rot (P t)) (fun t=>rot (Rm t)) (fun t=>rot (Rn t))
    (fun t i=>rot (F t i)) (fun t i=>rot (W t i)) (fun t i=>rot (Y t i))
    b a g K (rot e) (rot q) (fun i=>rot (z i)) (fun i=>rot (Y0 i)) g0 own al bn a0
    (fun i j=>by have H := Rot.preserves_limits _ _ (WL i) j; rwa [hr] at H)
    (fun t i hi=>by unfold rot;rw [Rot.dot_preserve];exact own0 t i hi) gp gl bl
    (fun i hi=>lrot _ _ _ (YL i hi))
    (fun t i hi=>by unfold rot;rw [Rot.dot_preserve];exact cap t i hi)
    (fun t i hi=>by unfold rot;rw [Rot.dot_preserve,Rot.dot_preserve];exact err t i hi)
    (fun t i hi=>by unfold rot;rw [Rot.dot_preserve,Rot.dot_preserve];exact axis t i hi)
    (Rot.preserves_limits _ _ RmL)
    (fun t=>by unfold rot;rw [Rot.dot_preserve];exact pb t)
    (Rot.preserves_limits _ _ RnL)
    (fun t=>by unfold rot;rw [Rot.dot_preserve];exact qb t)
    (fun i=>Rot.preserves_limits _ _ (fL i))
    (gw e eh) (by unfold rot;rw [Rot.dot_preserve];exact ep)
    ⟨gw q qh,by unfold rot;rw [Rot.dot_preserve];exact eq⟩ (by unfold rot;rw [Rot.dot_preserve];exact qp)
    (fun i=>⟨gw _ (zh i),by unfold rot;rw [Rot.dot_preserve];exact ez i⟩)
    (fun i=>by unfold rot;rw [Rot.dot_preserve];exact qz i)
    (fun t i=>by unfold rot;rw [Rot.dot_preserve];exact F_cap t i)
    (fun t i=>by unfold rot;rw [Rot.dot_preserve,Rot.dot_preserve];exact F_err t i)
  obtain ⟨P,C,D,I,V,Vlim,S⟩ := H
  refine ⟨σ,hσ,P,C,D,I,V,?_,S⟩
  intro e he
  have J := Vlim e he
  have E t (i : Fin (k+1)) :
      Fin.cases (rot (U (σ t))) (fun j=>rot (F (σ t) j)) i=
        rot (Fin.cases (U (σ t)) (F (σ t)) i) := Fin.cases rfl (fun i=>rfl) i
  have eq : (fun t=>dot
      (Fin.cases (rot (U (σ t))) (fun j=>rot (F (σ t) j)) e.1)
      (Fin.cases (rot (U (σ t))) (fun j=>rot (F (σ t) j)) e.2)) =
    (fun t=>dot (Fin.cases (U (σ t)) (F (σ t)) e.1) (Fin.cases (U (σ t)) (F (σ t)) e.2)) := by
    funext t
    rw [E,E]
    exact Rot.dot_preserve _ _
  rwa [eq] at J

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
