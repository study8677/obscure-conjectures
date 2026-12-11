import AWGNFourteenthHistoryCoverGuardTriangleWithFamilyRetained
import AWGNFourteenthRankFourMixedThenDisjointGuardTriangleWithRetained
import AWGNFourteenthTwoRetainedTailPick
import AWGNFinitePositiveCircuitReindex
import AWGNFourteenthFourTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_three_covers_second_triangle_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {vec : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω vec h)
    (hq : B.q=4) (ha : B.a=4) (count : base.length=h+f)
    (i : Fin B.q) (g d : Fin B.b) (dg : d≠g)
    (I : Fin 3→Fin B.q) (Ii : Function.Injective I) (ni : ∀ a,I a≠i)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω vec B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowOneGuardInitialActivationSevenResidual B i (I 0) g P y)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω vec σ)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (opp : ∀ a,(P.cov i).pk.val a+r*vec (B.D g) a=0)
    (gg : dot (vec (B.D g)) (vec (B.D d))=0)
    (J : Fin 3→Fin (4+(f+1))) (Ji : Function.Injective J) (c : Fin 3→R) (cp : ∀ a,0<c a) :
    let C : Fin 4→Fin (n+7)→R := Fin.cases X.val (fun a=>(P.cov (I a)).pk.val)
    let w₀ : Fin 4→R := Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight)
    let V : Fin (4+(f+1))→Fin (n+7)→R := Fin.addCases C (Fin.cases (vec (B.D d)) y)
    let w : Fin (4+(f+1))→R := Fin.addCases w₀ (Fin.cases 0 (fun _ : Fin f=>1))
    (∀ a,w (J a)=0) → coordinates (fun a=>V (J a)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,J i≠j)→0<w j ∧ V j=(fun _=>0)) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  intro C w₀ V w wz cz bas full
  classical
  let G := Fin.natAdd 4 (0:Fin (f+1))
  have hit : ∃ a,J a=G := by
    by_cases yes : ∃ a,J a=G
    · exact yes
    · have p := (full G (fun a h=>yes ⟨a,h⟩)).1
      simp only [G,w,Fin.addCases_right,Fin.cases_zero] at p
      grind only
  obtain ⟨z,ze⟩ := hit
  let p := omitFamilyIndex z
  have split x : w x=0→x≠G→∃ t : Fin 4,x=Fin.castAdd (f+1) t :=
    Fin.addCases (motive:=fun x=>w x=0→x≠G→∃ t : Fin 4,x=Fin.castAdd (f+1) t)
      (fun t _ _=>⟨t,rfl⟩)
      (fun b=>Fin.cases (motive:=fun b=>w (Fin.natAdd 4 b)=0→Fin.natAdd 4 b≠G→_)
        (fun _ no=>(no rfl).elim) (fun _ h _=>by simp only [w,Fin.addCases_right,Fin.cases_succ] at h;grind only) b) x
  have labels a : ∃ b : Fin 4,J (p a)=Fin.castAdd (f+1) b :=
    split _ (wz _) (fun h=>omitFamilyIndex_not z a (Ji (h.trans ze.symm)))
  let label a := Classical.choose (labels a)
  have le a : J (p a)=Fin.castAdd (f+1) (label a) := Classical.choose_spec (labels a)
  have lN : label 0≠label 1 := fun h=>(by decide : (0:Fin 2)≠1)
    (omitFamilyIndex_inj z (Ji ((le 0).trans ((congrArg (Fin.castAdd (f+1)) h).trans (le 1).symm))))
  have lValue a : V (J (p a))=C (label a) := by simp only [le,V,Fin.addCases_left]
  have lWeight a : w (J (p a))=w₀ (label a) := by simp only [le,w,Fin.addCases_left]
  have finiteZero b : y b=(fun _=>0) := by
    have no a : J a≠Fin.natAdd 4 b.succ := by
      intro e
      have bz := wz a
      rw [e] at bz
      simp only [w,Fin.addCases_right,Fin.cases_succ] at bz
      grind only
    simpa only [V,Fin.addCases_right,Fin.cases_succ] using (full _ no).2
  have carry (a b : Fin 2) (ab : a≠b) :
      ∃ coeff : Fin 3→R,(∀ t,0<coeff t) ∧
        PositiveTripleCancellation (C (label a)) (C (label b)) (vec (B.D d)) ∧
        CoordinateIndependent (Fin.cases (C (label b)) (fun _ : Fin 1=>vec (B.D d))) := by
    let perm : Fin 3→Fin 3 := Fin.cases (p a) (Fin.cases (p b) (fun _ : Fin 1=>z))
    have uv : p a≠p b := fun e=>ab (omitFamilyIndex_inj z e)
    have Ki : Function.Injective perm := by
      intro u v eq
      rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) u with rfl|rfl|rfl <;>
        rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) v with rfl|rfl|rfl
      all_goals first | rfl | exact (uv eq).elim | exact (uv eq.symm).elim |
        exact (omitFamilyIndex_not z a eq).elim | exact (omitFamilyIndex_not z a eq.symm).elim |
        exact (omitFamilyIndex_not z b eq).elim | exact (omitFamilyIndex_not z b eq.symm).elim
    obtain ⟨c',cp',cz',bi⟩ := positive_circuit_reindex (fun a=>V (J a)) c cp cz bas perm Ki
    have row0 : V (J (perm 0))=C (label a) := lValue a
    have row1 : V (J (perm 1))=C (label b) := lValue b
    have row2 : V (J (perm 2))=vec (B.D d) := by rw [show perm 2=z from rfl,ze];simp only [G,V,Fin.addCases_right,Fin.cases_zero]
    have tri : PositiveTripleCancellation (C (label a)) (C (label b)) (vec (B.D d)) := by
      refine ⟨c' 0,c' 1,c' 2,cp' 0,cp' 1,cp' 2,fun j=>?_⟩
      have hh := congrFun cz' j
      change AwgnFieldProjection.finSum (fun a=>c' a*V (J (perm a)) j)=0 at hh
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at hh
      change c' 0*V (J (perm 0)) j+(c' 1*V (J (perm 1)) j+c' 2*V (J (perm 2)) j)=0 at hh
      rw [row0,row1,row2] at hh
      grind only
    have idEq : (fun a : Fin 2=>V (J (perm a.succ)))=
        Fin.cases (C (label b)) (fun _ : Fin 1=>vec (B.D d)) := by
      funext a
      rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl
      · exact row1
      · exact row2
    exact ⟨c',cp',tri,idEq ▸ bi⟩
  let stage (v : Fin B.q) (vi : v≠i) :=
    Classical.choice (B.low_one_guard_initial_activation i v (Ne.symm vi) g P iz r rp opp K0 sp y yl)
  have da b : B.D d≠B.activatesOneSites i g b := Fin.addCases
    (motive:=fun b=>B.D d≠B.activatesOneSites i g b)
    (fun b=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da d i b)
    (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using fun h=>dg (B.di h)) b
  have eg a : dot (B.activatesOneProbes i g a) (vec (B.D d))=0 :=
    Fin.addCases (motive:=fun a=>dot (B.activatesOneProbes i g a) (vec (B.D d))=0)
      (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
      (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using gg) a
  have coverOutside (a b : Fin 2) (ab : a≠b) (v : Fin 3) (va : v.succ≠label a) (vb : v.succ≠label b) :
      (P.cov (I v)).pk.val=(fun _=>0) := by
    have all t : t=p a∨t=p b∨t=z :=
      (by decide : ∀ a b z : Fin 3,a≠b→a≠z→b≠z→∀ t,t=a∨t=b∨t=z)
        (p a) (p b) z (fun e=>ab (omitFamilyIndex_inj z e)) (omitFamilyIndex_not z a) (omitFamilyIndex_not z b) t
    have out t : J t≠Fin.castAdd (f+1) v.succ := by
      rcases all t with rfl|rfl|rfl
      · rw [le a]
        exact fun e=>va (Fin.ext (congrArg (fun x : Fin (4+(f+1))=>x.val) e.symm))
      · rw [le b]
        exact fun e=>vb (Fin.ext (congrArg (fun x : Fin (4+(f+1))=>x.val) e.symm))
      · rw [ze]
        intro e
        have ee:=congrArg (fun x : Fin (4+(f+1))=>x.val) e
        change 4=v.val+1 at ee
        exact (by have hh:=v.isLt;omega : False)
    simpa only [V,C,Fin.addCases_left,Fin.cases_succ] using (full _ out).2
  have head (a b : Fin 2) (ab : a≠b) (v : Fin 3) (ea : label a=0) (eb : label b=v.succ) :
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
    obtain ⟨_,_,tri,ind⟩ := carry a b ab
    have v0 : C (label a)=X.val := by rw [ea];rfl
    have v1 : C (label b)=(P.cov (I v)).pk.val := by rw [eb];rfl
    rw [v0,v1] at tri
    rw [v1] at ind
    obtain ⟨A0,A1,A2,p0,p1,p2,rel⟩ := tri
    have xz : X.weight=0 := by
      have e := wz (p a)
      rw [lWeight,ea] at e
      exact e
    have kz : (P.cov (I v)).pk.weight=0 := by
      have e := wz (p b)
      rw [lWeight,eb] at e
      exact e
    have anti : X.val=(fun j=> -((A1/A0)*(P.cov (I v)).pk.val j+(A2/A0)*vec (B.D d) j)) := by
      funext j
      have norm := awgn_normalize_quad A0 A1 A2 0 (X.val j) ((P.cov (I v)).pk.val j) (vec (B.D d) j) 0 p0
        (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using rel j)
      simp only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] at norm
      grind only
    obtain ⟨k,l,kv,lv,kl⟩ := (by decide : ∀ v : Fin 3,∃ k l,k≠v∧l≠v∧k≠l) v
    let M := twoRetainedOwners (I k) (I l)
    let pick := twoRetainedTailPick B.k (I k) (I l)
    have mm : ∀ a,M a≠i := Fin.cases (motive:=fun a=>M a≠i) (ni k) (fun _=>ni l)
    have mv : ∀ a,I v≠M a := Fin.cases (motive:=fun a=>I v≠M a)
      (fun h=>kv (Ii h.symm)) (fun _ h=>lv (Ii h.symm))
    have rk := (B.four_tail_rank_exact hq count i (I v) (I k) (I l) (Ne.symm (ni v)) (Ne.symm (ni k))
      (Ne.symm (ni l)) (mv 0) (mv 1) (fun h=>kl (Ii h))).trans ha
    have mz z : (P.cov (M z)).pk.val=(fun _=>0) := Fin.cases (motive:=fun z=>(P.cov (M z)).pk.val=(fun _=>0))
      (coverOutside a b ab k (by rw [ea];exact Fin.succ_ne_zero _) (by rw [eb];exact fun e=>kv (Fin.succ_inj.mp e)))
      (fun _=>coverOutside a b ab l (by rw [ea];exact Fin.succ_ne_zero _) (by rw [eb];exact fun e=>lv (Fin.succ_inj.mp e))) z
    exact B.history_cover_guard_triangle_with_family_retained M (twoRetainedOwners_injective (fun e=>kl (Ii e))) (I v) mv d pick
      (B.two_retained_tail_pick_independent (I k) (I l) (fun e=>kl (Ii e))) P K0 sp y yl (by omega)
      H.stage H.mem H.inj (stage (I v) (ni v)).jdis (fun a=>(stage (M a) (mm a)).jdis) da H.fdis
      H.pInd H.pW H.pY (stage (I v) (ni v)).pTail (fun a=>(stage (M a) (mm a)).pTail) eg σ ss X xz kz
      (A1/A0) (A2/A0) (dual_positive_quantities_nonzero _ _ p1 p0).2.2.2
      (dual_positive_quantities_nonzero _ _ p2 p0).2.2.2 anti ind (stage (I v) (ni v)).pJ
      (fun a=>(stage (M a) (mm a)).pJ)
      (fun a=>by rw [mz a,AwgnFieldProjection.dot_zero_right]) (fun a=>by rw [mz a,AwgnFieldProjection.dot_zero_right])
      (fun a=>by rw [finiteZero a,AwgnFieldProjection.dot_zero_right]) (fun a=>by rw [finiteZero a,AwgnFieldProjection.dot_zero_right])
  have pure (v t : Fin 3) (ev : label 0=v.succ) (et : label 1=t.succ) :
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
    obtain ⟨_,_,tri,ind⟩ := carry 0 1 (by decide)
    have v0 : C (label 0)=(P.cov (I v)).pk.val := by rw [ev];rfl
    have v1 : C (label 1)=(P.cov (I t)).pk.val := by rw [et];rfl
    rw [v0,v1] at tri
    rw [v1] at ind
    have vz : (P.cov (I v)).pk.weight=0 := by
      have e := wz (p 0)
      rw [lWeight,ev] at e
      exact e
    have tz : (P.cov (I t)).pk.weight=0 := by
      have e := wz (p 1)
      rw [lWeight,et] at e
      exact e
    have vt : v≠t := fun h=>lN (ev.trans ((congrArg Fin.succ h).trans et.symm))
    obtain ⟨m₀,mv,mt⟩ := (by decide : ∀ v t : Fin 3,∃ m,m≠v∧m≠t) v t
    have rk := (B.four_tail_rank_exact hq count i (I v) (I t) (I m₀) (Ne.symm (ni v)) (Ne.symm (ni t))
      (Ne.symm (ni m₀)) (fun h=>vt (Ii h)) (fun h=>mv (Ii h.symm)) (fun h=>mt (Ii h.symm))).trans ha
    have mz := coverOutside 0 1 (by decide) m₀ (by rw [ev];exact fun e=>mv (Fin.succ_inj.mp e))
      (by rw [et];exact fun e=>mt (Fin.succ_inj.mp e))
    exact B.rank_four_mixed_then_disjoint_guard_triangle_with_retained i (I v) (I t) (I m₀)
      (ni v) (ni t) (fun h=>vt (Ii h)) (ni m₀) (fun h=>mv (Ii h.symm)) (fun h=>mt (Ii h.symm))
      g d dg (by omega) P K0 sp y yl iz r rp opp gg vz tz tri ind
      (fun a=>by rw [finiteZero a,AwgnFieldProjection.dot_zero_right])
      (fun a=>by rw [finiteZero a,AwgnFieldProjection.dot_zero_right])
      (by rw [mz,AwgnFieldProjection.dot_zero_right]) (by rw [mz,AwgnFieldProjection.dot_zero_right])
  have select x : x=0∨∃ v : Fin 3,x=v.succ :=
    Fin.cases (motive:=fun x=>x=0∨∃ v : Fin 3,x=v.succ) (Or.inl rfl) (fun v=>Or.inr ⟨v,rfl⟩) x
  rcases select (label 0) with h0|⟨v,hv⟩
  · rcases select (label 1) with h1|⟨t,ht⟩
    · exact (lN (h0.trans h1.symm)).elim
    · exact head 0 1 (by decide) t h0 ht
  · rcases select (label 1) with h1|⟨t,ht⟩
    · exact head 1 0 (by decide) v h1 hv
    · exact pure v t hv ht

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
