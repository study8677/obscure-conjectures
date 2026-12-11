import AWGNPairTriangleOneGuardRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21500000 in
theorem PairTriangleTwoRegularDivergentPacket.reactivate_last_guard {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (r i : Fin 2)
    (sep : dot (v (L.D (other_polar_label i))) (v (L.D i))=0)
    (H : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
      (pairTriangleGuardSites L r (fun _ : Fin 1=>i)) (pairTriangleGuardProbes L r (fun _ : Fin 1=>i)))
    (σ : Nat→Nat) (ss : StrictSteps σ) (c : R) (cp : 0<c)
    (B : PreparedBlockCrossBudget (fun t=>P.W (H.σ (σ t))) (fun t=>Z (H.σ (σ t))) P.o
      (fun D=>D∈base) (fun t=>s (H.σ (σ t))) K P.Sa
      (pairTriangleGuardSites L r (fun _ : Fin 1=>i)) (fun t=>H.θ (σ t))) :
    let j := other_polar_label i
    let A := pairTriangleGuardSites L r (fun _ : Fin 1=>i)
    let A' : Fin ((pairTriangleArity r+1)+1)→CentroidBlock m := Fin.addCases A (fun _ : Fin 1=>L.D j)
    let E' := joinVectors (pairTriangleGuardProbes L r (fun _ : Fin 1=>i)) (fun _ : Fin 1=>v (L.D j))
    let ψ := fun t=>H.σ (σ t)
    let U := fun t=>coordinates (fun k=>Z (ψ t) (A k)) (H.θ (σ t))
    let Q := fun t=>orthogonalResidual (fun k=>P.W (ψ t) (B.p k)) (B.hp t) (U t)
    let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    let norm := fun t=>orthogonalResidual (P.W (ψ t)) (P.frame.2.2.2.2.2.2.2.1 (ψ t)) (U t)
    let x := fun k=> -(c*v (L.D j) k)
    RealConverges κ 0 →
    (∀ k,RealConverges (fun t=>κ t*Q t k) (x k)) →
    (∀ k,RealConverges (fun t=>κ t*norm t k) (x k)) →
    Nonempty (ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame A' E') := by
  intro j A A' E' ψ U Q κ norm x wL xL xG
  let E := pairTriangleGuardProbes L r (fun _ : Fin 1=>i)
  let V := fun _ : Fin 1=>v (L.D j)
  let M := fun _ : Fin 1=>L.D j
  let good := fun D=>D∈base
  let c' := fun _ : Fin 1=>c
  have ij : i≠j := Ne.symm (other_polar_label_ne i)
  have da : ∀ k,L.D j≠A k := L.guard_sites_disjoint r (fun _ : Fin 1=>i) _ (L.ad j r)
    (fun _ h=>ij (L.di h).symm)
  have ai : Function.Injective A := L.guard_sites_injective r (fun _ : Fin 1=>i) (fun _ _ _=>Subsingleton.elim _ _)
  have Ai : Function.Injective A' := fin_join_injective_disjoint A M ai
    (fun _ _ _=>Subsingleton.elim _ _) (fun k _=>Ne.symm (da k))
  have Ag k : good (A' k) := Fin.addCases (motive:=fun k=>good (A' k))
    (fun k=>by simpa only [A',Fin.addCases_left] using L.guard_sites_mem r (fun _ : Fin 1=>i) k)
    (fun _=>by simpa only [A',Fin.addCases_right] using L.dm j) k
  let E0 := fun k=>v (L.A r (pairTriangleLocalTail r k))
  let E1 := fun _ : Fin 1=>v (L.D i)
  have E1i : CoordinateIndependent E1 :=
    independent_injective_owner_subframe _ L.dd (fun _ : Fin 1=>i) (fun _ _ _=>Subsingleton.elim _ _)
  have Vi : CoordinateIndependent V :=
    independent_injective_owner_subframe _ L.dd (fun _ : Fin 1=>j) (fun _ _ _=>Subsingleton.elim _ _)
  have Ei : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join E0 E1
    (L.local_tail_independent r) E1i (fun k _=>L.eo r (pairTriangleLocalTail r k) i)
  have EV k l : dot (E k) (V l)=0 := Fin.addCases (motive:=fun k=>dot (E k) (V l)=0)
    (fun k=>by simpa only [E,pairTriangleGuardProbes,joinVectors,Fin.addCases_left,V] using L.eo r (pairTriangleLocalTail r k) j)
    (fun _=>by simpa only [E,pairTriangleGuardProbes,joinVectors,Fin.addCases_right,V] using (dot_comm _ _).trans sep) k
  have ind : CoordinateIndependent E' := AwgnFieldProjection.independent_orthogonal_join E V Ei Vi EV
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga P.frame
  have nm D (dg : good D) k : dot (P.W0 k) (v D)=0 := geom.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) k
  have eN k a : dot (P.W0 k) (E a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 k) (E a)=0)
    (fun a=>by simpa only [E,pairTriangleGuardProbes,joinVectors,Fin.addCases_left] using nm _ (L.am r (pairTriangleLocalTail r a)) k)
    (fun _=>by simpa only [E,pairTriangleGuardProbes,joinVectors,Fin.addCases_right] using nm _ (L.dm i) k) a
  have VN k a : dot (P.W0 k) (E' a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 k) (E' a)=0)
    (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using eN k a)
    (fun _=>by simpa only [E',joinVectors,Fin.addCases_right] using nm _ (L.dm j) k) a
  have xnz : ∃ k,x k≠0 := by
    by_cases T : ∃ k,x k≠0
    · exact T
    · exfalso
      have P0 : v (L.D j)=(fun _=>0) := by
        funext k
        have N : x k=0 := Classical.byContradiction (fun h=>T ⟨k,h⟩)
        change -(c*v (L.D j) k)=0 at N
        have C:=AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
        have R0:=congrArg (fun a:R=>a*(1/c)) N
        grind only
      have Z0 := L.dd (fun k=>if k=j then (1:R) else 0)
      have v0 : coordinates (fun k=>v (L.D k)) (fun k=>if k=j then (1:R) else 0)=(fun _=>0) := by
        funext k
        change finSum (fun a=>(if a=j then (1:R) else 0)*v (L.D a) k)=0
        have eq : (fun a=>(if a=j then (1:R) else 0)*v (L.D a) k)=(fun a=>if a=j then v (L.D j) k else 0) := by
          funext a;by_cases h : a=j
          · subst a;simp only [ite_true,Lean.Grind.Semiring.one_mul]
          · simp only [h,ite_false,AwgnFieldToolkit.zero_mul]
        rw [eq,AwgnFieldProjection.finSum_single,congrFun P0 k]
      have E0 := Z0 (congrFun v0) j
      simp only [ite_true] at E0
      grind only
  obtain ⟨k,nz⟩ := xnz
  let Mσ := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>limit_along_strict_steps u a h σ ss
  have gap := vanishing_to_nonzero_scale_ratio (fun t=>norm t k) (fun t=>H.g (σ t)) κ _ nz
    (fun _=>compact_weight_positive _ _) (Mσ _ _ (H.small k)) (xG k)
  have room i j : ∃ D:R,0≤D ∧ ∃ N,∀ t,N≤t→realAbs (H.Cal (σ t) i j/(H.g (σ t)*H.θ (σ t) j))≤D := by
    obtain ⟨D,D0,N,hn⟩ := H.cRoom i j
    exact ⟨D,D0,N,fun t h=>hn _ (Nat.le_trans h (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  have hist k l (ne : k≠l) := (H.hist k l ne).elim
    (fun h=>Or.inl (nested_pair_coarse_along_steps _ _ _ _ _ σ ss h))
    (fun h=>Or.inr (nested_directed_sharp_along_steps _ _ _ _ σ ss h))
  have ψs : StrictSteps ψ := strict_steps_compose_sequences H.σ σ H.ss ss
  let Lψ := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>limit_along_strict_steps u a h ψ ψs
  let frψ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga ψ ψs P.frame
  have eq : x=(fun k=> -(coordinates V c' k)) := by
    funext k
    simp only [AwgnFieldProjection.coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero,V,c',x]
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (ψ t) (L.D j)) 0
  have wL' : RealConverges w 0 := by simpa only [w,L.dz] using Lψ _ _ (P.iw _ (L.dm j))
  have vL k : RealConverges (fun t=>w t*Z (ψ t) (L.D j) k) (v (L.D j) k) := Lψ _ _ (P.iv _ (L.dm j) k)
  have defL : RealConverges (fun t=>κ t*w t*(K-dot (U t) (Z (ψ t) (L.D j)))) (-(dot x (v (L.D j)))) :=
    nested_fine_macro_deficit_limit U (fun t=>Z (ψ t) (L.D j)) Q (fun t=>Z (ψ t) (L.D j)) κ w K x (v (L.D j))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      wL wL' xL vL (B.external_relative _ (L.dm j) da)
  obtain ⟨J,θ,tp,tm,rate,probe,g,gp,small,sr,hist',Cal,cL,cRoom⟩ :=
    multistage_regular_fixed_probes_history (fun t=>P.W (ψ t)) P.W0 geom.1 (fun i j=>Lψ _ _ (P.WL i j))
      E V ind VN (fun t=>Z (ψ t)) P.o good A M Ag Ai (fun t=>s (ψ t)) κ (fun t=>H.g (σ t))
      K P.H P.Q P.Sa P.Ga frψ K0 (fun t=>sp _) (fun t=>H.gp (σ t)) (fun _=>compact_weight_positive _ _)
      gap (fun t=>H.θ (σ t)) (fun t=>H.Cal (σ t)) (fun t=>H.tp _) (fun t=>H.tm _) room
      x c' (fun _=> -(dot x (v (L.D j)))) (fun _=>cp) eq (fun i j=>Mσ _ _ (H.cL i j))
      (fun _ k=>vL k) (fun _=>wL') xG (fun _=>defL) (fun i=>Mσ _ _ (H.sr i)) hist
  exact ⟨⟨(fun t=>ψ (t+J)),strict_steps_compose_sequences ψ (fun t=>t+J) ψs
    (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J),θ,tp,tm,rate,probe,g,gp,small,sr,hist',Cal,cL,cRoom⟩⟩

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
