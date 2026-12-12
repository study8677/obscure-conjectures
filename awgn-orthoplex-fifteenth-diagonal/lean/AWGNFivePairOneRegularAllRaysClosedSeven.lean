import AWGNFivePairGuardOpposedPhysicalEnergy
import AWGNFivePairsThirdDivergerIsGuardOpposed
import AWGNFourteenthFivePairsOneRegularPositiveSpanEnergySevenResidual
import AWGNFourteenthFivePairsOneRegularTwoOpposedMacrosEnergySevenResidual
import AWGNWeightedMixedProfiles

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos)
open AwgnBisection (StrictSteps)

private theorem five_pair_coeff_divide (a b x y : R) (ap : 0<a) (e : a*x+b*y=0) :
    x= -((b/a)*y) := by
  have J := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show a≠0 by grind only)
  have p : x+(b/a)*y=0 := by
    calc
      x+(b/a)*y = (a*x+b*y)*(1/a) := by grind only
      _ = 0 := by rw [e,AwgnFieldToolkit.zero_mul]
  grind only

set_option maxHeartbeats 15000000 in
theorem five_pair_one_regular_all_rays_closed_seven {m n f : Nat}
    {V : Fin m→Fin (n+7)→R} {L : List (AwgnFieldProjection.VectorBlock R (n+7))} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (val : CentroidBlock m→Fin (n+7)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (A : Fin 5→Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (ag : ∀ i j,A i j∈centroidBlocks C) (ai : ∀ i,Function.Injective (A i))
    (dg : D∈centroidBlocks C) (da : ∀ i j,D≠A i j)
    (dis : ∀ i j,i≠j→∀ u v,A i u≠A j v)
    (az : ∀ i j,ω (A i j)=0) (dz : ω D=0)
    (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>val (A i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fm : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fd : ∀ i j a,F i≠A j a) (df : ∀ i,D≠F i) (y : Fin f→Fin (n+7)→R)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x)
    :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((4+f:Nat):R))*(((4+f:Nat):R))-((4+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  have hv D (dm : D∈centroidBlocks C) j :
      RealConverges (fun s=>w s D*T s*D.center X s j) (val D j) := by
    have E : (fun s=>w s D*centroidCodeScaled X T s D j)=(fun s=>w s D*T s*D.center X s j) := by
      funext s;unfold centroidCodeScaled;grind only
    exact E ▸ vl D dm j
  have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω val w0 wl hv
  have orth i Y (yg : Y∈centroidBlocks C) (yd : ∀ j,Y≠A i j) :
      dot (val (A i 0)) (val Y)=0 ∧ dot (val (A i 1)) (val Y)=0 := by
    have Z := congrArg (dot (val Y)) (lz i)
    rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at Z
    change l i 0*dot (val Y) (val (A i 0))+l i 1*dot (val Y) (val (A i 1))=0 at Z
    rw [AwgnFieldProjection.dot_comm (val Y) (val (A i 0)),
      AwgnFieldProjection.dot_comm (val Y) (val (A i 1))] at Z
    have H j := px _ (ag i j) Y yg (Ne.symm (yd j)) (az i j)
    have P0 := lp i 0
    have P1 := lp i 1
    have Lo := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (H 0) (le_of_lt P0)
    have Hi := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (H 1) (le_of_lt P1)
    have I := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l i 0≠0 by grind only)
    have J := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l i 1≠0 by grind only)
    have zz : l i 0*dot (val (A i 0)) (val Y)=0 ∧ l i 1*dot (val (A i 1)) (val Y)=0 := by grind only
    have W := congrArg (fun x:R=>x*(1/l i 0)) zz.1
    have Y := congrArg (fun x:R=>x*(1/l i 1)) zz.2
    exact ⟨by grind only,by grind only⟩
  have ed0 i := (orth i D dg (da i)).1
  have ed1 i := (orth i D dg (da i)).2
  have pairOr (i j : Fin 5) (ne : i≠j) : dot (val (A i 1)) (val (A j 1))=0 :=
    (orth i (A j 1) (ag j 1) (fun u=>dis j i (Ne.symm ne) 1 u)).2
  have ep i j : 0<dot (val (A i j)) (val (A i j)) := by
    apply centroid_heavy_self_positive
    have P := mass _ (ag i j)
    rwa [az,AwgnFieldToolkit.zero_add] at P
  have dp : 0<dot (val D) (val D) := by
    apply centroid_heavy_self_positive
    have P := mass _ dg
    rwa [dz,AwgnFieldToolkit.zero_add] at P
  have ei : CoordinateIndependent (fun i=>val (A i 1)) :=
    AwgnFieldProjection.orthogonal_independent _ (fun i h=>by have P:=ep i 1;change dot (val (A i 1)) (val (A i 1))=0 at h;grind only) pairOr
  obtain ⟨ψ,ps,result⟩ := fourteenth_actual_five_pairs_one_regular_beginSevenResidual C hfull reg ho X hX T
    rank K hk0 ht hT cap w ω val w0 wl vl mass A D ag ai dg da dis az dz l lp lz ei ed0 ed1 F fm fi fd df y hvF φ φ0 φ1
  rcases result with done|ret
  · exact ⟨ψ,ps,done⟩
  · obtain ⟨P⟩ := ret
    let Xψ := fun u=>X (ψ u)
    let Tψ := fun u=>T (ψ u)
    let sψ := fun u=>(1:R)/Tψ u
    have Xl i j := limit_along_strict_steps _ _ (hX i j) ψ ps
    have sp t : 0<sψ t := inverse_positive_of_positive _ (ht (ψ t))
    rcases actual_five_pairs_one_regular_multi_positive_or_opposedSevenResidual C hfull reg ho Xψ Xl Tψ sψ K hk0 sp
      ω val A D F y ag ai dg da dis fm fi fd df az dz
      (fun i=>ep i 0) dp l lp lz ei ed1 pairOr P φ φ0 φ1 with
      ⟨η,es,low⟩|rays
    · exact ⟨(fun u=>ψ (η u)),strict_steps_compose_sequences ψ η ps es,low⟩
    · have finish r (rz : (P.pk r).weight=0) (c : R) (cp : 0<c)
          (rep : (P.pk r).val=(fun j=> -(c*val D j))) :=
        P.guard_opposed_physical_energy C hfull reg ho Xψ Xl Tψ sψ K hk0 sp ω val A D F y
          ag ai dg da dis fm fi fd df az dz (fun i=>ep i 0) dp ei
          (fun i j=>Fin.cases (motive:=fun j=>dot (val (A i j)) (val D)=0) (ed0 i)
            (fun j=>by
              have e : j=(0:Fin 1) := Subsingleton.elim _ _
              subst j
              exact ed1 i) j)
          pairOr l lp lz r rz c cp rep φ φ0 φ1
      have repD (r : Fin 5) {a b : R} (ap : 0<a) (bp : 0<b)
          (rel : ∀ j,a*(P.pk r).val j+b*val D j=0) :
          ∃ c:R,0<c ∧ (P.pk r).val=(fun j=> -(c*val D j)) := by
        let c := b/a
        have cp : 0<c := by
          have H := mul_pos bp (inverse_positive_of_positive _ ap)
          dsimp [c];grind only
        refine ⟨c,cp,?_⟩
        funext j
        exact five_pair_coeff_divide a b _ _ ap (rel j)
      have append (η : Nat→Nat) (es : StrictSteps η)
          (low : ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((4+f:Nat):R))*(((4+f:Nat):R))-((4+f:Nat):R))-ε≤
            orderedTangentEnergy φ (Tψ (η t)*Tψ (η t)) (Xψ (η t))) :
          ∃ σ : Nat→Nat,StrictSteps σ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((4+f:Nat):R))*(((4+f:Nat):R))-((4+f:Nat):R))-ε≤
            orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) :=
        ⟨(fun t=>ψ (η t)),strict_steps_compose_sequences ψ η ps es,low⟩
      obtain ⟨r,t,rt,rz,tz,op|⟨a,b,ap,bp,e⟩|⟨a,b,ap,bp,e⟩⟩ := rays
      · obtain ⟨a,b,ap,bp,e⟩ := op
        have anti : OpposedNormalRays (P.pk t).val (P.pk r).val :=
          opposed_normal_rays_swap _ _ (opposed_normal_from_two_positive_coefficients _ _ ⟨a,b,ap,bp,e⟩)
        by_cases pos : ∀ k,k≠r→k≠t→0<(P.pk k).weight
        · obtain ⟨η,es,low⟩ := actual_five_pairs_one_regular_two_opposed_macs_energySevenResidual
            C hfull reg ho Xψ Xl Tψ sψ K hk0 sp ω val A D F y ag ai dg da dis fm fi fd df az dz
            (fun i=>ep i 0) dp l lp lz ei ed1 pairOr P r t rt rz tz pos anti φ φ0 φ1
          exact append η es low
        · obtain ⟨k,kr,kt,kz⟩ : ∃ k,k≠r ∧ k≠t ∧ (P.pk k).weight=0 := by
            apply Classical.byContradiction
            intro H
            apply pos
            intro k kr kt
            have z : (P.pk k).weight≠0 := fun e=>H ⟨k,kr,kt,e⟩
            have p:=(P.pk k).weight0
            grind only
          let c := b/a
          have cp : 0<c := by
            have H := mul_pos bp (inverse_positive_of_positive _ ap)
            dsimp [c];grind only
          have rep : (P.pk r).val=(fun j=> -(c*(P.pk t).val j)) := by
            funext j
            exact five_pair_coeff_divide a b _ _ ap (e j)
          obtain ⟨δ,d0,p⟩ := P.third_diverger_is_guard_opposed_seven sp ag dis fm fi fd D dg da df dz dp
            az l lp lz ei ed1 r t k kr kt rz tz kz c cp rep
          obtain ⟨η,es,low⟩ := finish k kz δ d0 p
          exact append η es low
      · obtain ⟨c,cp,p⟩ := repD r ap bp e
        obtain ⟨η,es,low⟩ := finish r rz c cp p
        exact append η es low
      · obtain ⟨c,cp,p⟩ := repD t ap bp e
        obtain ⟨η,es,low⟩ := finish t tz c cp p
        exact append η es low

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
