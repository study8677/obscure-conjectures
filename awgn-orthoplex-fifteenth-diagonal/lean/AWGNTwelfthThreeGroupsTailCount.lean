import AWGNTwelfthSecondMixedLeavesTriple

namespace AwgnCompletion
local notation "R" => RatCompletion

private theorem finite_family_card_le_list {X : Type} {p : Nat} (L : List X) (a : Fin p→X)
    (am : ∀ i,a i∈L) (ai : Function.Injective a) : p≤L.length := by
  classical
  have hit i : ∃ j : Fin L.length,L.get j=a i := by
    obtain ⟨j,h⟩ := List.mem_iff_get.mp (am i)
    exact ⟨j,h⟩
  let j i := Classical.choose (hit i)
  have eq i := Classical.choose_spec (hit i)
  exact fin_injective_length_le j (fun u w h=>ai ((eq u).symm.trans ((congrArg L.get h).trans (eq w))))

private def joinedSiteEntries {X : Type} {p q : Nat} (A : Fin p→X) (B : Fin q→X) : Fin (p+q)→X :=
  Fin.addCases A B

private theorem joinedSiteEntries_mem {X : Type} {p q : Nat} (L : List X) {A : Fin p→X} {B : Fin q→X}
    (am : ∀ i,A i∈L) (bm : ∀ i,B i∈L) : ∀ i,joinedSiteEntries A B i∈L :=
  fun i=>Fin.addCases (motive:=fun i=>joinedSiteEntries A B i∈L)
    (fun a=>by simpa only [joinedSiteEntries,Fin.addCases_left] using am a)
    (fun a=>by simpa only [joinedSiteEntries,Fin.addCases_right] using bm a) i

private theorem joinedSiteEntries_dis {X : Type} {p q : Nat} {A : Fin p→X} {B : Fin q→X} {x : X}
    (am : ∀ i,x≠A i) (bm : ∀ i,x≠B i) : ∀ i,x≠joinedSiteEntries A B i :=
  fun i=>Fin.addCases (motive:=fun i=>x≠joinedSiteEntries A B i)
    (fun a=>by simpa only [joinedSiteEntries,Fin.addCases_left] using am a)
    (fun a=>by simpa only [joinedSiteEntries,Fin.addCases_right] using bm a) i

theorem TenthLowFamilyLabelsSixResidual.rank_three_two_guard_count_from_sites {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    (count : base.length=8+f) (hb : B.b=2)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    (B.k i+B.k j)+B.k k=3 := by
  let I := joinedSiteEntries (B.A i) (B.A j)
  have im := joinedSiteEntries_mem base (B.am i) (B.am j)
  have ii : Function.Injective I := fin_join_injective_disjoint _ _ (B.ai i) (B.ai j) (B.dis i j ij)
  have ik' w a : B.A k w≠I a := joinedSiteEntries_dis (B.dis k i (Ne.symm ik) w) (B.dis k j (Ne.symm jk) w) a
  let J := joinedSiteEntries I (B.A k)
  have jm := joinedSiteEntries_mem base im (B.am k)
  have ji : Function.Injective J := fin_join_injective_disjoint _ _ ii (B.ai k) (fun a b=>Ne.symm (ik' b a))
  have dj a : ∀ b,B.D a≠J b :=
    joinedSiteEntries_dis (joinedSiteEntries_dis (B.da a i) (B.da a j)) (B.da a k)
  let K := joinedSiteEntries J B.D
  have km := joinedSiteEntries_mem base jm B.dm
  have ki : Function.Injective K := fin_join_injective_disjoint _ _ ji B.di (fun a b=>Ne.symm (dj b a))
  have fk a : ∀ b,B.F a≠K b := joinedSiteEntries_dis
    (joinedSiteEntries_dis (joinedSiteEntries_dis (B.fa a i) (B.fa a j)) (B.fa a k))
    (fun b=>Ne.symm (B.df b a))
  have cap := finite_family_card_le_list base (joinedSiteEntries K B.F) (joinedSiteEntries_mem base km B.fm)
    (fin_join_injective_disjoint _ _ ki B.fi (fun a b=>Ne.symm (fk b a)))
  change ((((B.k i+1)+(B.k j+1))+(B.k k+1))+B.b)+f≤base.length at cap
  have i' := B.kpos i
  have j' := B.kpos j
  have k' := B.kpos k
  omega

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
