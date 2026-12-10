import AWGNEighthOwnerTripleReferenceLine
import AWGNPhysicalWeightedDeficitTail
import AWGNTripleReferenceCompactZero
import AWGNFourInteriorUnionFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1400000 in
/-- Convert the exact balanced, weighted physical four-block projection
to the required original macro/receiver score limits. -/
theorem four_balanced_physical_union_line {m n r k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 4→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : ∀ i j,A i=A j→i=j)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (p : Fin r→Fin n) (ρ : Fin r→Fin 4) (pi : ∀ i j,p i=p j→i=j)
    (po : ∀ i,o (p i)=A (ρ i)) (co : ∀ i,(∃ j,o i=A j)→∃ q,p q=i)
    (hi : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (γ : Nat→Fin 4→R) (γ0 : ∀ t i,0<γ t i) (γ1 : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (Re Rp Rq : Nat→Fin (n+4)→R) (e x y : Fin (n+4)→R)
    (wi : CoordinateIndependent W0)
    (eh : ∀ i,dot (W0 i) e=0) (xh : ∀ i,dot (W0 i) x=0) (yh : ∀ i,dot (W0 i) y=0)
    (ep : 0<dot e e) (ex : dot e x=0) (ey : dot e y=0)
    (det : 0<dot x x*dot y y-dot x y*dot x y)
    (rL : ∀ j,RealConverges (fun t=>Re t j) (e j))
    (xL : ∀ j,RealConverges (fun t=>Rp t j) (x j))
    (yL : ∀ j,RealConverges (fun t=>Rq t j) (y j))
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (F : Fin k→CentroidBlock m) (fg : ∀ i,good (F i)) (Fd : ∀ i j,F i≠A j)
    (f : Fin k→Fin (n+4)→R)
    (FL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fN : ∀ i j,dot (W0 j) (f i)=0)
    (fe : ∀ i,dot e (f i)=0) (fx : ∀ i,dot x (f i)=0) (fy : ∀ i,dot y (f i)=0) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hi t) (U t)
    (∀ t,dot (Re t) (P t)=0) → (∀ t,dot (Rp t) (P t)=0) → (∀ t,dot (Rq t) (P t)=0) →
    ∃ J : Nat,∃ σ : Nat→Nat,StrictSteps σ ∧
      TargetMacroLimitEdges k (fun t=>U (σ t+J)) (fun t i=>Z (σ t+J) (F i)) := by
  intro U P r0 x0 y0
  obtain ⟨a,b,a0,b0,al,bL,J,JH⟩ := physical_weighted_deficit_projection_tail W Z o A good ag ai s
    K H Q S G sp frame p ρ pi po hi γ γ0 γ1 rate
  obtain ⟨_,_,_,_,_,_,og,_,_,_,_,_,_,_,_,_,_⟩ := frame
  let g := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  have gL D (dg : good D) : RealConverges (fun t=>g t D) (ω D) ∧
      ∀ j,RealConverges (fun t=>g t D*Z t D j) (v D j) :=
    inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z t D) (fun t=>w t D) 0 _ _
      (fun t=>w0 t D) (wl D dg) (vl D dg) (mass D dg)
  have relB D (dg : good D) : RealConverges (fun t=>b t/g t D) 0 := by
    have E : (fun t=>b t/g t D)=(fun t=>b t*centroidRawProfile (Z t D)) := by
      funext t
      have H : g t D*centroidRawProfile (Z t D)=1 := compact_weight_profile_mass _ _
      have Q : (b t/g t D)*g t D=b t := AwgnFieldToolkit.div_mul_cancel (by
        have P:=compact_weight_positive (fun _ : Fin 1=>Z t D) 0
        change 0<g t D at P
        grind only)
      grind only
    rw [E]
    exact bL D dg
  let mk := fun t=>t+J
  have ML (f : Nat→R) (x : R) (h : RealConverges f x) :=
    convergence_after_common_tail _ _ h J
  let own := fun i=>∃ j,o i=A j
  have ownerZero t i (h : own i) : dot (W (mk t) i) (P (mk t))=0 := by
    obtain ⟨j,hj⟩ := co i h
    rw [←hj]
    exact orthogonal_residual_spec (fun j=>W (mk t) (p j)) (hi (mk t)) _ j
  have outside (i : Fin n) (nq : ¬own i) (j : Fin 4) : o i≠A j := fun H=>nq ⟨j,H⟩
  have later t : J≤mk t := by dsimp [mk];omega
  let E : Fin 3→Fin (n+4)→R := Fin.cases e (Fin.cases x (fun _ : Fin 1=>y))
  let R3 : Nat→Fin 3→Fin (n+4)→R := fun t=>Fin.cases (Re (mk t)) (Fin.cases (Rp (mk t)) (fun _ : Fin 1=>Rq (mk t)))
  have Ei : CoordinateIndependent E := append_singleton_orthogonal_basis _ _
    (gram_det_independent_pair x y det) ep (fun i=>Fin.cases ex (fun _=>ey) i)
  have EN i j : dot (W0 j) (E i)=0 := Fin.cases (eh j) (fun i=>Fin.cases (xh j) (fun _=>yh j) i) i
  have refs (i : Fin 3) j : RealConverges (fun t=>R3 t i j) (E i j) := Fin.cases (ML _ _ (rL j)) (fun i=>Fin.cases (ML _ _ (xL j))
      (fun _=>ML _ _ (yL j)) i) i
  have ort t i : dot (R3 t i) (P (mk t))=0 :=
    Fin.cases (r0 (mk t)) (fun i=>Fin.cases (x0 (mk t)) (fun _=>y0 (mk t)) i) i
  have fo i j : dot (E j) (f i)=0 := Fin.cases (fe i) (fun j=>Fin.cases (fx i) (fun _=>fy i) j) j
  obtain ⟨σ,ss,edge⟩ := owner_three_reference_compact_line (fun t=>U (mk t)) (fun t=>P (mk t))
    (fun t=>W (mk t)) (fun t i=>Z (mk t) (o i)) W0 (fun i=>v (o i))
    (fun t i=>g (mk t) (o i)) (fun i=>ω (o i))
    (fun t=>a (mk t)) (fun t=>b (mk t)) K own R3 E wi Ei EN
    (fun i j=>ML _ _ (WL i j)) (fun t=>a0 (mk t)) (ML _ _ al) (fun t=>b0 (mk t)) ownerZero
    (fun t i _=>compact_weight_positive _ _)
    (fun i _=>ML _ _ (gL _ (og i)).1) (fun i _=>ML _ _ (relB _ (og i)))
    (fun i _ j=>ML _ _ ((gL _ (og i)).2 j))
    (fun t i no=>((JH _ (later t)).1 _ (og i) (outside i no)).1)
    (fun t i no=>((JH _ (later t)).1 _ (og i) (outside i no)).2)
    (fun t i no=>(JH _ (later t)).2 i (outside i no))
    refs ort (fun t i=>Z (mk t) (F i)) f (fun i j=>ML _ _ (FL i j)) fN fo
    (fun t i=>((JH _ (later t)).1 _ (fg i) (Fd i)).1)
    (fun t i=>((JH _ (later t)).1 _ (fg i) (Fd i)).2)
  exact ⟨J,σ,ss,edge⟩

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
