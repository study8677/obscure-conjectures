import AWGNFourteenthAfterLoneGuardAllTriangles
import AWGNFourteenthLoneGuardActivatedPairDispatch
import AWGNFourteenthLoneGuardShortPairCircuit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

set_option maxHeartbeats 8000000 in
theorem fourteenth_diagonal_reduce_after_lone_guard_mixed_pair {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+10)→Fin (r+12)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (r+r+10)→Fin (r+12)→R)
      (Z : Nat→Fin (r+r+10)→Fin (r+12)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+12))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+10)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+5 → C.regularBlocks=[] →
      (∀ B∈C.singularBlocks,B.count=2) →
      ∀ (w : Nat→CentroidBlock (r+r+10)→R) (ω : CentroidBlock (r+r+10)→R)
        (v : CentroidBlock (r+r+10)→Fin (r+12)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        ∀ (h f : Nat), 7≤h → h≤10 → f+h-7=r-2 →
        ∀ (σ : Nat→Nat), StrictSteps σ →
        ∀ (B : FourteenthLowFamilyLabelsSevenResidual (n:=r+5) (f:=f) (centroidBlocks C) ω v h)
          (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈centroidBlocks C)
            (fun t=>centroidCodeScaled Z U (σ t)) (fun t=>(1:R)/U (σ t)) K B.A ω v B.l),
          B.dependent P → (h=2*B.q+B.b→∀ i,B.k i=1) → (h=11 → B.q=4 ∧ B.d=0 ∧ 1≤B.b ∧ B.b≤3) → ¬(h=B.q+7 ∧ B.b=2) → ¬(h=B.q+7 ∧ B.b=1) →
          (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
          ¬(h≤8 ∧ B.q=2 ∧ B.b=0) →
          (h≤8 → B.q=2 → ¬∃ (i j : Fin B.q) (c : R),i≠j ∧
            (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧ 0<c ∧
            ∀ u,(P.cov i).pk.val u+c*(P.cov j).pk.val u=0) →
          (h≤8 → B.q=2 → B.b=1 →
            ∃ (i j : Fin B.q) (d : Fin B.b),i≠j ∧ h=8 ∧ B.k j=4 ∧
              ∃ H : LowOneGuardInitialActivationSevenResidual B i j d P (fun i j=>v (B.F i) j/ω (B.F i)),
                H.secondOpposed) →
          (h≤8 → B.q=2 → 2≤B.b →
            ¬∃ (i j : Fin B.q) (c : Fin B.b→R),i≠j ∧ (P.cov i).pk.weight=0 ∧
              (∀ k,0<c k) ∧ ∀ u,(P.cov i).pk.val u+
                AwgnFieldProjection.coordinates (fun k=>v (B.D k)) c u=0) →
          ¬(h=B.q+6 ∧ B.b=0) → ¬(h=7 ∧ B.q=3 ∧ B.b=0) →
          (h=7 → B.q=3 → B.b=1 → B.opposed_two_macros P) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_after_lone_guard_all_triangles hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
    h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure pair
  by_cases sh : h=7 ∧ B.q=3 ∧ B.b=1
  · obtain ⟨hh,hq,hb⟩ := sh
    obtain ⟨z,E,Ei,Ez,I,c,Ii,cp,cz,out⟩ := pair hh hq hb
    have ŷ : f=r-2 := by omega
    let y := fun i j=>v (B.F i) j/ω (B.F i)
    have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
    rcases one_guard_circuit_labels_seven hb I Ii with ⟨J,Ji,Je⟩|⟨d,l,dl,more⟩
    · let j := E (J 0)
      let k := E (J 1)
      have ne : j≠k := fun e=>(by decide : (0:Fin 2)≠1) (Ji (Ei e))
      have eq : (fun i=>AwgnFieldProjection.joinVectors (fun i=>v (B.D i))
          (fun i=>(P.cov (E i)).pk.val) (I i))=(fun i=>(P.cov (E (J i))).pk.val) := by
        funext i
        rw [Je]
        simp only [AwgnFieldProjection.joinVectors,Fin.addCases_right]
      have C' : AwgnFieldProjection.coordinates (fun i=>(P.cov (E (J i))).pk.val) c=(fun _=>0) := eq ▸ cz
      obtain ⟨r,rp,rr⟩ := positive_two_support_opposed_ratio (fun i=>(P.cov (E (J i))).pk.val) c cp C'
      exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
        h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure
        (fun _ _ _=>⟨j,k,r,ne,Ez (J 0),Ez (J 1),rp,rr⟩)
    · let k := omitFamilyIndex l (0:Fin 1)
      have kl : k≠l := omitFamilyIndex_not l 0
      obtain ⟨p,kp⟩ := more k kl
      obtain ⟨r,rp,iz,op⟩ := B.two_row_guard_macro_circuit_is_opposition P E Ez I c cp l k (Ne.symm kl) d p dl kp cz
      let i := E p
      let i₀ := Fin.cast hq i
      let J : Fin 2→Fin B.q := fun u=>Fin.cast hq.symm (omitFamilyIndex i₀ u)
      have ji : Function.Injective J := fun a b e=>omitFamilyIndex_inj i₀
        (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
      have ni u : J u≠i := fun e=>omitFamilyIndex_not i₀ u (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
      have cnt : (centroidBlocks C).length=h+f := by rw [centroid_blocks_count,card];omega
      have upper := B.three_tail_rank_upper cnt i (J 0) (J 1) (Ne.symm (ni 0)) (Ne.symm (ni 1))
        (fun e=>(by decide : (0:Fin 2)≠1) (ji e))
      have rank : B.k i+(B.k (J 0)+B.k (J 1))=3 := by
        have p0:=B.kpos i;have p1:=B.kpos (J 0);have p2:=B.kpos (J 1)
        omega
      obtain ⟨H⟩ := B.low_one_guard_initial_activation i (J 0) (Ne.symm (ni 0)) d P iz r rp op hk sp y yL
      let col := Fin.natAdd (B.k i) (0:Fin 1)
      have gx u : dot (v (B.D d)) (P.cov (J u)).pk.val=0 := by
        obtain ⟨H'⟩ := B.low_one_guard_initial_activation i (J u) (Ne.symm (ni u)) d P iz r rp op hk sp y yL
        simpa only [col,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,AwgnFieldProjection.joinVectors,Fin.addCases_right]
          using H'.pJ col
      have gy u : dot (v (B.D d)) (y u)=0 := by
        simpa only [col,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,AwgnFieldProjection.joinVectors,Fin.addCases_right]
          using H.pY col u
      obtain ⟨R0⟩ := H.first_mixed_guard_family_packet J ni sp
      rcases R0.lone_guard_after_activation_closure_or_original_pair ji ni rank iz r rp op hk gx gy sp yL
        with three|closed|old
      · obtain ⟨three⟩ := three
        have e := three.energy C full reg ho (fun t=>Z (σ t))
          (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.fm B.fi φ hφ0 hφ1
        exact ⟨three.σ,by simpa only [ŷ] using e⟩
      · rcases closed with term|term
        · obtain ⟨term⟩ := term
          obtain ⟨τ,_ts,e⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
            (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi term φ hφ0 hφ1
          exact ⟨τ,by simpa only [ŷ] using e⟩
        · let α : Fin (B.k i+1)→R := fun j=>if j=0 then 1 else 0
          have αp j : 0≤α j := by dsimp [α];split <;> grind only
          have αm : AwgnFieldProjection.finSum α=1 := by
            unfold α
            rw [AwgnFieldProjection.finSum_single (fun _=>1)]
          obtain ⟨τ,_ts,e⟩ := one_macro_terminal_tangent_energySevenResidual C full reg ho
            (fun t=>Z (σ t)) (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t))
            (B.A i) B.F (B.am i) B.fm (fun j k=>Ne.symm (B.fa k i j)) B.fi
            (fun _=>α) (fun _=>αp) (fun _=>αm) φ hφ0 hφ1 term
          exact ⟨τ,by simpa only [ŷ] using e⟩
      · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
          h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure (fun _ _ _=>old)
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
      h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure (fun hh hq hb=>(sh ⟨hh,hq,hb⟩).elim)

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
