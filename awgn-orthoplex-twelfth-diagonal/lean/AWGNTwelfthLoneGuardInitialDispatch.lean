import AWGNTwelfthLoneGuardFourCircuitDispatch
import AWGNTwelfthLoneGuardTriangleDispatch
import AWGNTwelfthLoneGuardActivatedPairDispatch
import AWGNTwelfthRankThreeMixedPairCircuit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors)

set_option maxHeartbeats 23000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_lone_guard_initial_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    (ha : B.a=3) (hq : B.q=3) (hb : B.b=1) (cnt : base.length=7+f)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSixResidual base Z B.F (f+1) ∨ Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) ∨ B.opposed_two_macros P ∨
    (∃ (I : Fin 3→Fin B.q) (c : Fin 3→R), Function.Injective I ∧ (∀ i,(P.cov (I i)).pk.weight=0) ∧
      (∀ i,0<c i) ∧ coordinates (fun i=>(P.cov (I i)).pk.val) c=(fun _=>0) ∧
      (∀ i,CoordinateIndependent (fun j=>(P.cov (I (omitFamilyIndex i j))).pk.val))) ∨
    ∃ (i : Fin B.q) (d : Fin B.b) (r : R) (I : Fin 2→Fin B.q)
      (H : LowOneGuardInitialActivationSixResidual B i (I 0) d P y) (R0 : FirstMixedGuardFamilyPacket H I),
        0<r ∧ (P.cov i).pk.weight=0 ∧ (∀ u,(P.cov i).pk.val u+r*v (B.D d) u=0) ∧
        Function.Injective I ∧ (∀ k,I k≠i) ∧ B.k i+(B.k (I 0)+B.k (I 1))=3 ∧ R0.loneGuardPlaneFullTriple := by
  classical
  have cnt' : base.length=6+B.b+f := by rw [cnt,hb]
  obtain ⟨z,E,Ei,Ez,a,J,c,lo,hi,Ji,cp,cz,bas,_out,_budget,whole⟩ := B.rank_three_guarded_active_circuit ha P dep y yl
  have hasGuard {a : Nat} (J : Fin a→Fin (B.b+z)) :
      (∃ l d,J l=Fin.castAdd z d) ∨ ∃ I : Fin a→Fin z,∀ l,J l=Fin.natAdd B.b (I l) := by
    by_cases h : ∃ l d,J l=Fin.castAdd z d
    · exact Or.inl h
    · apply Or.inr
      have H l : ∃ i,J l=Fin.natAdd B.b i := by
        have test (w : Fin (B.b+z)) : J l=w→∃ i,J l=Fin.natAdd B.b i := by
          exact Fin.addCases (motive:=fun w=>J l=w→∃ i,J l=Fin.natAdd B.b i)
            (fun d eq=>(h ⟨l,d,eq⟩).elim) (fun i eq=>⟨i,eq⟩) w
        exact test _ rfl
      exact ⟨(fun l=>Classical.choose (H l)),(fun l=>Classical.choose_spec (H l))⟩
  have stages : a=1 ∨ a=2 ∨ a=3 := by omega
  rcases stages with rfl|rfl|rfl
  · rcases B.two_macro_pair_circuit_either_has_guard_or_opposes P E Ei Ez J Ji c cp cz with ⟨l,d,dl⟩|old
    · let k := omitFamilyIndex l (0:Fin 1)
      have kl : k≠l := omitFamilyIndex_not l 0
      obtain ⟨p,kp⟩ : ∃ p,J k=Fin.natAdd B.b p := by
        have t (w : Fin (B.b+z)) : J k=w→∃ p,J k=Fin.natAdd B.b p := by
          refine Fin.addCases (motive:=fun w=>J k=w→∃ p,J k=Fin.natAdd B.b p) ?_ ?_ w
          · intro e eq
            have ed : e=d := Fin.ext (by have a:=e.isLt;have b:=d.isLt;omega)
            exact (kl (Ji (eq.trans ((congrArg (Fin.castAdd z) ed).trans dl.symm)))).elim
          · exact fun p eq=>⟨p,eq⟩
        exact t _ rfl
      obtain ⟨r,rp,iz,opp⟩ := B.two_row_guard_macro_circuit_is_opposition P E Ez J c cp l k (Ne.symm kl) d p dl kp cz
      let i := E p
      let i₀ := Fin.cast hq i
      let I : Fin 2→Fin B.q := fun u=>Fin.cast hq.symm (omitFamilyIndex i₀ u)
      have ii : Function.Injective I := fun a b e=>omitFamilyIndex_inj i₀
        (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
      have ni u : I u≠i := fun e=>omitFamilyIndex_not i₀ u (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
      have rk := B.rank_three_count_from_six_and_guards cnt' i (I 0) (I 1) (Ne.symm (ni 0)) (Ne.symm (ni 1))
        (fun e=>(by decide : (0:Fin 2)≠1) (ii e))
      have rkk : B.k i+(B.k (I 0)+B.k (I 1))=3 := by omega
      obtain ⟨H⟩ := B.low_one_guard_initial_activation i (I 0) (Ne.symm (ni 0)) d P iz r rp opp K0 sp y yl
      let col := Fin.natAdd (B.k i) (0:Fin 1)
      have guardOr u : dot (v (B.D d)) (P.cov (I u)).pk.val=0 := by
        obtain ⟨H'⟩ := B.low_one_guard_initial_activation i (I u) (Ne.symm (ni u)) d P iz r rp opp K0 sp y yl
        simpa only [col,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using H'.pJ col
      have guardY u : dot (v (B.D d)) (y u)=0 := by
        simpa only [col,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using H.pY col u
      obtain ⟨R0⟩ := H.first_mixed_guard_family_packet I ni sp
      rcases R0.lone_guard_after_activation_only_triple_pending ii ni rkk iz r rp opp K0 guardOr guardY sp yl with win|win|old|tri
      · exact Or.inr (Or.inr (Or.inl win))
      · rcases win with two|one
        · exact Or.inr (Or.inl two)
        · exact Or.inl one
      · exact Or.inr (Or.inr (Or.inr (Or.inl old)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,d,r,I,H,R0,rp,iz,opp,ii,ni,rkk,tri⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl old)))
  · rcases hasGuard J with ⟨l,d,dl⟩|⟨I,IJ⟩
    · rcases B.rank_three_lone_guard_triangle_dispatch hq hb cnt P E Ei Ez J Ji c cp d l dl K0 sp y yl cz bas with two|one
      · exact Or.inr (Or.inl two)
      · exact Or.inl one
    · let M := fun l=>E (I l)
      have Mi : Function.Injective M := fun a b e=>Ji ((IJ a).trans ((congrArg (Fin.natAdd B.b) (Ei e)).trans (IJ b).symm))
      have rows : (fun i=>joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val) (J i))=
          (fun i=>(P.cov (M i)).pk.val) := by
        funext i
        rw [IJ]
        simp only [joinVectors,Fin.addCases_right,M]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M,c,Mi,(fun i=>Ez (I i)),cp,rows ▸ cz,?_⟩))))
      intro i
      have eq : (fun j=>joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val) (J (omitFamilyIndex i j)))=
          (fun j=>(P.cov (M (omitFamilyIndex i j))).pk.val) := funext (fun j=>congrFun rows _)
      exact eq ▸ bas i
  · obtain ⟨hit,_zero,finite⟩ := whole rfl
    have dp : B.b>0 := by omega
    let d : Fin B.b := ⟨0,dp⟩
    obtain ⟨l,lg⟩ := hit (Fin.castAdd z d)
    have yL : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) 0 := fun i j=>by
      simpa only [finite i] using yl i j
    exact Or.inl (B.rank_three_lone_guard_four_circuit_from_support hb cnt P E Ei Ez J Ji c cp d l lg K0 sp yL cz bas)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
