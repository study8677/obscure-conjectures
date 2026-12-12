import AWGNEighthExteriorRawReceiver

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 3300000 in
theorem eighth_exterior_interior_full_scores {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D)
    (inj : ∀ i j,exteriorSites A B D i=exteriorSites A B D j→i=j)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin (n+4)→R)
    (fg : ∀ i,good (F i)) (fd : ∀ i j,F i≠exteriorSites A B D j)
    (coverage : ∀ i,(∀ j,o i≠exteriorSites A B D j)→∃ j,o i=F j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (α β : Nat→Fin 2→R) (w u : Nat→R)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (wl : RealConverges w 0) (ul : RealConverges u 0)
    (v : CentroidBlock m→Fin (n+4)→R) (p q : Fin (n+4)→R)
    (bn : ∀ i,dot (W0 i) q=0) (dn : ∀ i,dot (W0 i) (v D)=0)
    (ab : dot (v (A 0)) (v (B 0))=0)
    (cA cB : R) (cAp : 0<cA) (cBp : 0<cB)
    (opA : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (opB : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (c d : R) (cp : 0<c) (dp : 0<d)
    (anti : ∀ j,p j= -(c*q j+d*v D j))
    (inde : CoordinateIndependent (Fin.cases q (fun _ : Fin 1=>v D))) :
    let hW := frame.2.2.2.2.2.2.2.1
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    RealConverges z 0 →
    EighthPhysicalExteriorRates W hW W0 Z s K A B D α β w u v p q 0 0 →
    normalizedPhysicalPairPacket W hW (fun t i=>Z t (A i)) s α w (v (A 0)) p →
    normalizedPhysicalPairPacket W hW (fun t i=>Z t (B i)) s β u (v (B 0)) q →
    ∃ J : Nat,∃ θ : Nat→Fin 5→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      ∀ i,RealConverges (fun t=>dot (coordinates (fun j=>Z (t+J) (exteriorSites A B D j)) (θ t))
        (Z (t+J) (F i))) 0 := by
  intro hW z zl rates packA packB
  obtain ⟨J,Θ,Γ,lam,mu,nu,mix,rAB,rAD,ms,boxA,boxB,bal⟩ :=
    eighth_exterior_interior_projected_balance W hW W0 WL Z s K A B D α β w u packA.1 packB.1
      am bm wp up v p q rates bn dn ab cA cB cAp cBp opA opB c d cp dp anti inde
  let W' := fun t=>W (t+J)
  let Z' := fun t=>Z (t+J)
  let s' := fun t=>s (t+J)
  let w' := fun t=>w (t+J)
  let u' := fun t=>u (t+J)
  let z' := fun t=>z (t+J)
  let α' := fun t=>α (t+J)
  let β' := fun t=>β (t+J)
  let A' := fun t i=>Z' t (A i)
  let B' := fun t i=>Z' t (B i)
  let D' := fun t=>Z' t D
  let N := fun t i=>centroidRawProfile (Z' t (exteriorSites A B D i))
  let ref := fun t=>exteriorSites (α' t) (β' t) 1
  let θ := fun t=>exteriorSites (Θ t) (Γ t) (nu t)
  let wt := fun t=>exteriorGroupValues (w' t) (u' t) (z' t)
  let mt := fun t=>exteriorGroupValues (lam t) (mu t) (nu t)
  let U := fun t=>coordinates (A' t) (α' t)
  let V := fun t=>coordinates (B' t) (β' t)
  let fG := fun t=>exteriorGroupValues (U t) (V t) (D' t)
  let gap := fun t i j=>K-dot (fG t i) (fG t j)
  have shift (P : Nat→R) (x : R) (h : RealConverges P x) := convergence_after_common_tail P x h J
  have frame' := physical_mixed_frame_tail_shift Z W o good s K H Q S G J frame
  have sg : ∀ i,good (exteriorSites A B D i) := by
    refine exterior_sites_cases (fun i=>good (exteriorSites A B D i)) ?_ ?_ ?_
    · intro i;simpa only [exteriorSites_A] using ag i
    · intro i;simpa only [exteriorSites_B] using bg i
    · simpa only [exteriorSites_D] using dg
  have ds i j (h : exteriorGroups i≠exteriorGroups j) : exteriorSites A B D i≠exteriorSites A B D j :=
    fun H=>h (congrArg exteriorGroups (inj i j H))
  have siteEq t l : exteriorSites (A' t) (B' t) (D' t) l=Z' t (exteriorSites A B D l) := by
    refine exterior_sites_cases (fun l=>exteriorSites (A' t) (B' t) (D' t) l=Z' t (exteriorSites A B D l))
      (fun j=>?_) (fun j=>?_) ?_ l <;> simp only [exteriorSites_A,exteriorSites_B,exteriorSites_D,A',B',D']
  have caps t i j (h : exteriorGroups i≠exteriorGroups j) :
      dot (exteriorSites (A' t) (B' t) (D' t) i) (exteriorSites (A' t) (B' t) (D' t) j)≤K := by
    have E l : exteriorSites (A' t) (B' t) (D' t) l=Z' t (exteriorSites A B D l) := by
      refine exterior_sites_cases (fun l=>exteriorSites (A' t) (B' t) (D' t) l=Z' t (exteriorSites A B D l))
        (fun j=>?_) (fun j=>?_) ?_ l <;> simp only [exteriorSites_A,exteriorSites_B,exteriorSites_D,A',B',D']
    rw [E,E]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,bound⟩ := frame'
    exact bound.2 t _ _ (sg i) (sg j) (ds i j h)
  obtain ⟨LA,LA0,lai,LAL⟩ := rates.shrinkA
  obtain ⟨LB,LB0,lbi,LBL⟩ := rates.shrinkB
  let lt := fun t=>exteriorGroupValues (LA (t+J)) (LB (t+J)) (centroidRawProfile (D' t))
  let Pt := fun t=>exteriorGroupValues (finSum (fun i=>α' t i*centroidRawProfile (A' t i)))
    (finSum (fun i=>β' t i*centroidRawProfile (B' t i))) (centroidRawProfile (D' t))
  have fwt : OwnerScaleFamily exteriorGroups s' ref θ N wt mt lt Pt gap := by
    have AB := rates.cross.1 (by simpa only [AwgnFieldToolkit.zero_mul] using limit_mul _ _ _ _ wl ul)
    have XX := eighth_exterior_owner_scale_family A' B' D' s' w' u' K α' β' Θ Γ lam mu nu
      (fun t=>LA (t+J)) (fun t=>LB (t+J)) (fun t=>sp _) (shift _ _ sL) (fun t=>packA.1 _)
      (fun t=>packB.1 _) (fun t=>am _) (fun t=>bm _) (fun t=>wp _) (fun t=>up _)
      (shift _ _ wl) (shift _ _ ul) mix (fun t=>(ms t).1) (fun t=>(ms t).2) boxA boxB
      c d cp dp (fun t=>LA0 _) (fun t=>LB0 _) (fun t=>lai _) (fun t=>lbi _)
      (fun i=>shift _ _ (packA.2.2.2.1 i)) (fun i=>shift _ _ (packB.2.2.2.1 i))
      (fun i=>shift _ _ (frame.1 _ (ag i))) (fun i=>shift _ _ (frame.1 _ (bg i)))
      (shift _ _ (frame.1 _ dg)) (shift _ _ LAL) (shift _ _ LBL) caps
      (shift _ _ zl) rAB rAD ⟨_,shift _ _ AB⟩ ⟨_,shift _ _ rates.cross.2.1⟩ ⟨_,shift _ _ rates.cross.2.2⟩
    simpa only [siteEq,N] using XX
  have coords t : coordinates (fun i=>Z' t (exteriorSites A B D i)) (θ t)=
      (fun j=>coordinates (A' t) (Θ t) j+coordinates (B' t) (Γ t) j+nu t*D' t j) := by
    have E : (fun i=>Z' t (exteriorSites A B D i))=exteriorSites (A' t) (B' t) (D' t) := by
      funext i
      refine exterior_sites_cases (fun i=>Z' t (exteriorSites A B D i)=exteriorSites (A' t) (B' t) (D' t) i)
        (fun j=>?_) (fun j=>?_) ?_ i <;> simp only [exteriorSites_A,exteriorSites_B,exteriorSites_D,A',B',D']
    rw [E]
    exact exterior_sites_coordinates ..
  have caps' t i j (h : exteriorGroups i≠exteriorGroups j) :
      (ref t i*ref t j)*(K-dot (Z' t (exteriorSites A B D i)) (Z' t (exteriorSites A B D j)))≤gap t (exteriorGroups i) (exteriorGroups j) := by
    have E l : exteriorSites (A' t) (B' t) (D' t) l=Z' t (exteriorSites A B D l) := by
      refine exterior_sites_cases (fun l=>exteriorSites (A' t) (B' t) (D' t) l=Z' t (exteriorSites A B D l))
        (fun j=>?_) (fun j=>?_) ?_ l <;> simp only [exteriorSites_A,exteriorSites_B,exteriorSites_D,A',B',D']
    rw [←E,←E]
    exact (exterior_group_cross_dominance (A' t) (B' t) (D' t) (α' t) (β' t) K
      (fun i=>le_of_lt (packA.1 _ i)) (fun i=>le_of_lt (packB.1 _ i)) (am _) (bm _) (caps t) i j h).2
  refine ⟨J,θ,fwt.tp,fwt.tm,?_⟩
  exact eighth_exterior_raw_scores_from_family W' W0 (fun i j=>shift _ _ (WL i j)) Z' o good
    (exteriorSites A B D) exteriorGroups sg ds F f fg fd coverage (fun i j=>shift _ _ (fl i j))
    s' K H Q S G frame' ref θ wt mt lt Pt gap fwt caps' (fun t=>by
      change orthogonalResidual (W' t) _ (coordinates (fun i=>Z' t (exteriorSites A B D i)) (θ t))=(fun _=>0)
      rw [coords]
      exact bal t)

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
