import AWGNFourteenthFourCompactEntriesMissingLabel
import AWGNFourteenthThreePairsOneGuardCircuitDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 10000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.four_compact_entries_classification {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=2)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (I : Fin 4→Fin (B.q+(B.b+f))) :
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) →
    (∃ d : Fin B.b,∀ i,∃ j,B.threePairsOneGuardIndices hq d j=I i) ∨
    (∃ i j : Fin B.q,i≠j ∧ ∀ a,∃ b,B.twoPairsTwoGuardIndices hb i j b=I a) := by
  intro g Iz
  obtain ⟨compact,r,none⟩ := B.four_compact_entries_missing_label hq hb P I Iz
  have row a : (∃ k : Fin B.q,I a=Fin.castAdd (B.b+f) k) ∨
      ∃ k : Fin B.b,I a=Fin.natAdd B.q (Fin.castAdd f k) := by
    by_cases h : (I a).val<B.q
    · exact Or.inl ⟨⟨(I a).val,h⟩,Fin.ext rfl⟩
    · have c := compact a
      let d : Fin B.b := ⟨(I a).val-B.q,by omega⟩
      exact Or.inr ⟨d,Fin.ext (by change (I a).val=B.q+((I a).val-B.q);omega)⟩
  by_cases head : r.val<B.q
  · let miss : Fin 3 := Fin.cast hq (⟨r.val,head⟩ : Fin B.q)
    let i := Fin.cast hq.symm (omitFamilyIndex miss 0)
    let j := Fin.cast hq.symm (omitFamilyIndex miss 1)
    have ij : i≠j := by
      intro e
      have u : omitFamilyIndex miss (0:Fin 2)=omitFamilyIndex miss 1 :=
        Fin.ext (congrArg (fun u : Fin B.q=>u.val) e)
      exact (by decide : (0:Fin 2)≠1) (omitFamilyIndex_inj miss u)
    refine Or.inr ⟨i,j,ij,fun a=>?_⟩
    rcases row a with ⟨k,ka⟩|⟨d,da⟩
    · have no : Fin.cast hq k≠miss := by
        intro e
        have w := congrArg (fun u : Fin 3=>u.val) e
        have q := congrArg (fun u : Fin (B.q+(B.b+f))=>u.val) ka
        exact none a (q.trans w)
      obtain ⟨u,ue⟩ := (omitFamilyIndex_covers miss (Fin.cast hq k)).resolve_left no
      have two : ∀ u : Fin 2,u=0 ∨ u=1 := by decide
      rcases two u with e|e
      · subst u
        have ke : k=i := Fin.ext (congrArg (fun u : Fin 3=>u.val) ue)
        exact ⟨0,by rw [ka,ke];rfl⟩
      · subst u
        have ke : k=j := Fin.ext (congrArg (fun u : Fin 3=>u.val) ue)
        exact ⟨1,by rw [ka,ke];rfl⟩
    · have e : Fin.cast hb.symm (Fin.cast hb d)=d := Fin.ext rfl
      refine ⟨(Fin.cast hb d).succ.succ,?_⟩
      simp only [twoPairsTwoGuardIndices,Fin.cases_succ,e,da]
  · have rr := r.isLt
    let miss : Fin 2 := Fin.cast hb (⟨r.val-B.q,by omega⟩ : Fin B.b)
    let d := Fin.cast hb.symm (omitFamilyIndex miss (0:Fin 1))
    refine Or.inl ⟨d,fun a=>?_⟩
    rcases row a with ⟨k,ka⟩|⟨k,ka⟩
    · have e : Fin.cast hq.symm (Fin.cast hq k)=k := Fin.ext rfl
      exact ⟨Fin.castAdd 1 (Fin.cast hq k),by simp only [threePairsOneGuardIndices,Fin.addCases_left,e,ka]⟩
    · have ne : Fin.cast hb k≠miss := by
        intro e
        have q := congrArg (fun u : Fin (B.q+(B.b+f))=>u.val) ka
        have w := congrArg (fun u : Fin 2=>u.val) e
        change (I a).val=B.q+k.val at q
        change k.val=r.val-B.q at w
        exact none a (by omega)
      obtain ⟨u,e⟩ := (omitFamilyIndex_covers miss (Fin.cast hb k)).resolve_left ne
      have e0 : u=0 := Fin.ext (by have p:=u.isLt;omega)
      subst u
      have kd : k=d := Fin.ext (congrArg (fun x : Fin 2=>x.val) e)
      exact ⟨Fin.natAdd 3 (0:Fin 1),by simp only [threePairsOneGuardIndices,Fin.addCases_right,ka,kd]⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
