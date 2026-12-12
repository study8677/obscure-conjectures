import AWGNFourteenthHeightNineTwoCoversSelectedGuardTetrahedronDispatch
import AWGNFourteenthRankThreeTetrahedronAtMostOneExteriorGuard
import AWGNFourteenthThreeTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel)

set_option maxHeartbeats 18500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_nine_three_covers_two_guards_tetrahedron_route {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=3) (ha : B.a=3) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let w : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (I : Fin 4→Fin (B.q+(B.b+f))) (c : Fin 4→R),
      Function.Injective I → (∀ i,w (I i)=0) → (∀ i,0<c i) →
      coordinates (fun i=>V (I i)) c=(fun _=>0) →
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
      (¬∀ d : Fin B.b,∃ a,I a=Fin.natAdd B.q (Fin.castAdd f d)) →
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
      Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro V w I c Ii Iz cp cz bas ort hits
  classical
  obtain ⟨g,gout⟩ : ∃ g : Fin B.b,∀ a,I a≠Fin.natAdd B.q (Fin.castAdd f g) := by
    apply Classical.byContradiction
    intro no
    apply hits
    intro g
    apply Classical.byContradiction
    intro miss
    exact no ⟨g,fun a e=>miss ⟨a,e⟩⟩
  have rest : ∀ g : Fin 3,∃ d e,d≠e ∧ d≠g ∧ e≠g ∧ (∀ a,a=d∨a=e∨a=g) := by decide
  obtain ⟨d',e',ne',dg',eg',abc⟩ := rest (Fin.cast hb g)
  let d : Fin B.b := Fin.cast hb.symm d'
  let e : Fin B.b := Fin.cast hb.symm e'
  have de : d≠e := fun eq=>ne' (Fin.ext (congrArg (fun a : Fin B.b=>a.val) eq))
  have dg : d≠g := fun eq=>dg' (Fin.ext (congrArg (fun a : Fin B.b=>a.val) eq))
  have eg : e≠g := fun eq=>eg' (Fin.ext (congrArg (fun a : Fin B.b=>a.val) eq))
  have wG q : q=d∨q=e∨q=g := by
    rcases abc (Fin.cast hb q) with a|a|a
    · exact Or.inl (Fin.ext (congrArg (fun a : Fin 3=>a.val) a))
    · exact Or.inr (Or.inl (Fin.ext (congrArg (fun a : Fin 3=>a.val) a)))
    · exact Or.inr (Or.inr (Fin.ext (congrArg (fun a : Fin 3=>a.val) a)))
  have present q (ne : q≠g) : ∃ a,I a=Fin.natAdd B.q (Fin.castAdd f q) := by
    apply Classical.byContradiction
    intro no
    exact ne (B.rank_three_tetrahedron_at_most_one_exterior_guard ha P y yl I (bas 0) ort
      q g (fun a e=>no ⟨a,e⟩) gout)
  obtain ⟨a,ad⟩ := present d dg
  obtain ⟨b,be⟩ := present e eg
  have ab : a≠b := by
    intro p
    have eq := ad.symm.trans ((congrArg I p).trans be)
    have vals := congrArg (fun a : Fin (B.q+(B.b+f))=>a.val) eq
    change B.q+d.val=B.q+e.val at vals
    exact de (Fin.ext (by omega))
  obtain ⟨u,z,ua,ub,za,zb,uz⟩ :=
    (by decide : ∀ a b : Fin 4,∃ u z,u≠a∧u≠b∧z≠a∧z≠b∧u≠z) a b
  have split x : w x=0→(∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨
      (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d)) := by
    refine Fin.addCases (motive:=fun x=>w x=0→(∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨
      (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ x
    · exact fun i _=>Or.inl ⟨i,rfl⟩
    · intro a
      refine Fin.addCases (motive:=fun a=>w (Fin.natAdd B.q a)=0→
        (∃ i : Fin B.q,Fin.natAdd B.q a=Fin.castAdd (B.b+f) i) ∨
        (∃ d : Fin B.b,Fin.natAdd B.q a=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ a
      · exact fun d _=>Or.inr ⟨d,rfl⟩
      · intro b eq
        have bad : (1:R)=0 := by simpa only [w,Fin.addCases_right] using eq
        grind only
  have cover t (ta : t≠a) (tb : t≠b) : ∃ i : Fin B.q,I t=Fin.castAdd (B.b+f) i := by
    rcases split (I t) (Iz t) with ok|⟨q,qe⟩
    · exact ok
    · rcases wG q with eq|eq|eq
      · have qd : q=d := eq
        rw [qd] at qe
        exact (ta (Ii (qe.trans ad.symm))).elim
      · have qe' : q=e := eq
        rw [qe'] at qe
        exact (tb (Ii (qe.trans be.symm))).elim
      · rw [eq] at qe
        exact (gout t qe).elim
  obtain ⟨i,iu⟩ := cover u ua ub
  obtain ⟨j,jz⟩ := cover z za zb
  have ij : i≠j := fun p=>uz (Ii (iu.trans ((congrArg (Fin.castAdd (B.b+f)) p).trans jz.symm)))
  have missing {q : Nat} (hq : q=3) (i j : Fin q) : ∃ k,i≠k ∧ j≠k := by
    subst q
    exact (by decide : ∀ i j : Fin 3,∃ k,i≠k ∧ j≠k) i j
  obtain ⟨k,ik,jk⟩ := missing hq i j
  have rk := (B.three_tail_rank_exact count hq i j k ij ik jk).trans ha
  let G : Fin 2→Fin B.b := Fin.cases d (fun _=>e)
  have Gi : Function.Injective G := twoRetainedOwners_injective de
  have Go t : G t≠g := Fin.cases (motive:=fun t=>G t≠g) dg (fun _=>eg) t
  exact B.height_nine_two_covers_selected_guard_tetrahedron_dispatch i j k ij ik jk rk G Gi g Go P K0 sp y yl
    I c Ii Iz cp cz bas ort (by
      intro t
      rcases (by decide : ∀ a b u z : Fin 4,a≠b→u≠a→u≠b→z≠a→z≠b→u≠z→∀ t,t=a∨t=b∨t=u∨t=z)
        a b u z ab ua ub za zb uz t with rfl|rfl|rfl|rfl
      · exact ⟨2,ad.symm⟩
      · exact ⟨3,be.symm⟩
      · exact ⟨0,iu.symm⟩
      · exact ⟨1,jz.symm⟩)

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
