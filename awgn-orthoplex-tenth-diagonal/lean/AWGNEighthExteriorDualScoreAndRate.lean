import AWGNEighthExteriorAntipodalDualFullRate
import AWGNEighthExteriorDualSingletonScore
import AWGNRelativeScoreFinitePrefix
import AWGNPhysicalFourInteriorResult

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 2600000 in
theorem eighth_exterior_antipodal_dual_merge_with_singleton_score_and_rate {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A B : Fin 2→CentroidBlock m) (E : CentroidBlock m)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin (n+4)→R)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (eg : good E)
    (ab : ∀ i j,A i≠B j) (ae : ∀ i,A i≠E) (be : ∀ i,B i≠E)
    (coverage : ∀ i,(∀ j,o i≠A j)→(∀ j,o i≠B j)→o i≠E→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (s w u : Nat→R) (K H Q C G : R) (K0 : 0≤K)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q C G)
    (α β : Nat→Fin 2→R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (wl : RealConverges w 0) (ul : RealConverges u 0)
    (v : CentroidBlock m→Fin (n+4)→R) (p q : Fin (n+4)→R)
    (qp : 0<dot q q) (AB : dot (v (A 0)) (v (B 0))=0)
    (ant : ∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0) :
    let hw := frame.2.2.2.2.2.2.2.1
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (A i)) s α w (v (A 0)) p →
    normalizedPhysicalPairPacket W hw (fun t i=>Z t (B i)) s β u (v (B 0)) q →
    EighthPhysicalExteriorRates W hw W0 Z s K A B E α β w u v p q 0 0 →
    ∃ c:R,0<c ∧ dot p q= -(c*dot q q) ∧
    ∃ J : Nat, ∃ Θ Γ : Nat→Fin 2→R, ∃ lam mu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/u (t+J)) c ∧
      (∀ t,finSum (Θ t)=lam t ∧ finSum (Γ t)=mu t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i)) ∧
      (∀ t i,0<Γ t i ∧ mu t*β (t+J) i≤2*Γ t i ∧ Γ t i≤2*(mu t*β (t+J) i)) ∧
      let ref : Fin 3→Fin (n+4)→R := Fin.cases (v (A 0)) (Fin.cases (v (B 0)) (fun _ : Fin 1=>q))
      let M := fun t j=>coordinates (fun i=>Z (t+J) (A i)) (Θ t) j+coordinates (fun i=>Z (t+J) (B i)) (Γ t) j
      let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (M t)
      let Y := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) E)
      (∀ t i,dot (ref i) (P t)=0) ∧
      RelativeScoreTail (fun t=>dot (M t) (Z (t+J) E)) (fun t=>dot (P t) (Y t)) K ∧
      ∀ j,RealConverges (fun t=>(w (t+J)/lam t)*P t j) 0 := by
  intro hw PA PB rates
  have oq := rates.orthLimits q (Or.inr (Or.inl rfl))
  obtain ⟨c,cp,dp,J,Θ,Γ,lam,mu,mix,ratio,ms,boxA,boxB,bal,rate⟩ :=
    eighth_exterior_antipodal_two_pair_three_probe_merge_with_full_rate W hw (fun t i=>Z t (A i)) (fun t i=>Z t (B i))
      s α β am bm w u wp up (v (A 0)) (v (B 0)) p q rates.ownedNonzero.1 rates.ownedNonzero.2 qp
      AB oq.1 oq.2 ant PA PB
  let L (Y : Nat→R) (a : R) (h : RealConverges Y a) := convergence_after_common_tail Y a h J
  let M := fun t j=>coordinates (fun i=>Z (t+J) (A i)) (Θ t) j+coordinates (fun i=>Z (t+J) (B i)) (Γ t) j
  obtain ⟨LA,LA0,NA,lab⟩ := rates.shrinkA
  obtain ⟨LB,LB0,NB,lbb⟩ := rates.shrinkB
  have wu : RealConverges (fun t=>w t*u t) 0 := by
    simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ wl ul
  have gapAB := L _ _ (rates.cross.1 wu)
  have gapAE := L _ _ rates.cross.2.1
  have gapBE := L _ _ rates.cross.2.2
  have sf := physical_mixed_frame_tail_shift Z W o good s K H Q C G J frame
  obtain ⟨I,hI⟩ := eighth_exterior_dual_singleton_raw_relative (fun t=>W (t+J)) (fun t=>Z (t+J)) o good
    A B E F f ag bg eg ab ae be coverage (fun i j=>L _ _ (fl i j))
    (fun t=>s (t+J)) (fun t=>w (t+J)) (fun t=>u (t+J)) K H Q C G K0 sf
    (fun t=>α (t+J)) (fun t=>β (t+J)) Θ Γ lam mu (fun t=>LA (t+J)) (fun t=>LB (t+J))
    (fun t=>sp (t+J)) (L _ _ sL) (fun t=>PA.1 (t+J)) (fun t=>PB.1 (t+J))
    (fun t=>am (t+J)) (fun t=>bm (t+J))
    (fun t=>wp (t+J)) (fun t=>up (t+J)) (L _ _ wl) (L _ _ ul)
    mix (fun t=>(ms t).1) (fun t=>(ms t).2) boxA boxB c cp
    (fun t=>LA0 (t+J)) (fun t=>LB0 (t+J)) (fun t=>NA (t+J)) (fun t=>NB (t+J))
    (fun i=>L _ _ (PA.2.2.2.1 i)) (fun i=>L _ _ (PB.2.2.2.1 i))
    (L _ _ lab) (L _ _ lbb) ratio ⟨_,gapAB⟩ ⟨_,gapAE⟩ ⟨_,gapBE⟩
  have cap t : dot (M t) (Z (t+J) E)≤K := by
    let sites : Fin 4→CentroidBlock m := Fin.addCases (motive:=fun _=>CentroidBlock m) A B
    let θ : Fin 4→R := Fin.addCases (motive:=fun _=>R) (Θ t) (Γ t)
    have eq : M t=coordinates (fun i=>Z (t+J) (sites i)) θ := by
      funext j
      unfold coordinates
      rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=2)]
      simp only [sites,θ,Fin.addCases_left,Fin.addCases_right,M,coordinates]
    have one : finSum θ=1 := by
      rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=2)]
      simp only [θ,Fin.addCases_left,Fin.addCases_right,(ms t).1,(ms t).2,(mix t).2.2]
    have nonneg (i : Fin 4) : 0≤θ i := by
      refine Fin.addCases (m:=2) (n:=2) (motive:=fun i=>0≤θ i) ?_ ?_ i
      · intro j;simpa only [θ,Fin.addCases_left] using le_of_lt (boxA t j).1
      · intro j;simpa only [θ,Fin.addCases_right] using le_of_lt (boxB t j).1
    have cross (i : Fin 4) : dot (Z (t+J) (sites i)) (Z (t+J) E)≤K := by
      refine Fin.addCases (m:=2) (n:=2) (motive:=fun i=>dot (Z (t+J) (sites i)) (Z (t+J) E)≤K) ?_ ?_ i
      · intro j;simpa only [sites,Fin.addCases_left] using frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (t+J) _ _ (ag j) eg (ae j)
      · intro j;simpa only [sites,Fin.addCases_right] using frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (t+J) _ _ (bg j) eg (be j)
    rw [eq]
    exact centroid_dot_cap _ _ _ K one nonneg cross
  refine ⟨c,cp,dp,J,Θ,Γ,lam,mu,mix,ratio,ms,boxA,boxB,bal,?_,rate⟩
  exact relative_score_tail_remove_shift _ _ K I cap hI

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
