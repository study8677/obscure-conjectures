import AWGNFourteenthLowVariableSimplexLabelsSevenResidual
import AWGNFinitePositiveCircuitReindex
import AWGNIndependentTwoBeforeTails

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum CoordinateIndependent joinVectors)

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

theorem FourteenthLowFamilyLabelsSevenResidual.three_tail_rank_upper {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (count : base.length=h+f)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    (B.k i+B.k j)+B.k k+B.b+3≤h := by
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


private theorem independent_rank_of_represented_rows {m d e : Nat} (V : Fin m→Fin d→R)
    (A : Fin e→Fin d→R) (VI : CoordinateIndependent V)
    (c : Fin m→Fin e→R) (rep : ∀ i,coordinates A (c i)=V i) : m≤e := by
  apply AwgnFieldProjection.ambient_dimension_bound c
  intro u z i
  apply VI u _ i
  intro j
  calc
    finSum (fun i=>u i*V i j) = finSum (fun i=>finSum (fun k=>u i*(c i k*A k j))) := by
      congr 1
      funext i
      rw [←rep,coordinates,AwgnFieldProjection.finSum_scale]
    _ = finSum (fun k=>finSum (fun i=>u i*(c i k*A k j))) := AwgnFieldProjection.finSum_swap _
    _ = finSum (fun k=>A k j*finSum (fun i=>u i*c i k)) := by
      congr 1
      funext k
      rw [←AwgnFieldProjection.finSum_scale]
      congr 1
      funext i
      grind only
    _ = 0 := by simp only [z,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]

private theorem simplex_vertex_in_positive_tail_span {k d : Nat} (A : Fin (k+1)→Fin d→R)
    (l : Fin (k+1)→R) (l0 : 0<l 0) (lz : coordinates A l=(fun _=>0)) :
    ∀ j,∃ c : Fin k→R,coordinates (fun z=>A z.succ) c=A j := by
  classical
  intro j
  refine Fin.cases ?_ ?_ j
  · let c : Fin k→R := fun i=>(-1/l 0)*l i.succ
    refine ⟨c,?_⟩
    funext h
    have E := congrFun lz h
    unfold coordinates at E ⊢
    rw [AwgnFieldProjection.finSum_succ] at E
    change l 0*A 0 h+finSum (fun i : Fin k=>l i.succ*A i.succ h)=0 at E
    have C : (fun i : Fin k=>c i*A i.succ h)=(fun i=>(-1/l 0)*(l i.succ*A i.succ h)) := by
      funext i;dsimp [c];grind only
    rw [C,AwgnFieldProjection.finSum_scale]
    have N : l 0≠0 := by grind only
    have inv := AwgnFieldToolkit.div_mul_cancel (a:=(-1:R)) N
    have X := congrArg (fun a:R=>(-1/l 0)*a) E
    grind only
  · intro i
    refine ⟨fun j=>if j=i then 1 else 0,?_⟩
    funext j
    unfold coordinates
    have E : (fun z=> (if z=i then (1:R) else 0)*A z.succ j)=(fun z=>if z=i then A i.succ j else 0) := by
      funext z
      by_cases hz : z=i
      · subst z; simp only [ite_true,Lean.Grind.Semiring.one_mul]
      · simp only [hz,ite_false,AwgnFieldToolkit.zero_mul]
    rw [E,AwgnFieldProjection.finSum_single]

private theorem coordinate_join_left {m k d : Nat} (A : Fin m→Fin d→R) (B : Fin k→Fin d→R)
    (c : Fin m→R) :
    coordinates (joinVectors A B) (Fin.addCases c (fun _ : Fin k=>0))=coordinates A c := by
  funext j
  rw [AwgnFieldProjection.join_coordinates]
  simp only [Fin.addCases_left,Fin.addCases_right,coordinates,AwgnFieldToolkit.zero_mul,
    AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]

private theorem coordinate_join_right {m k d : Nat} (A : Fin m→Fin d→R) (B : Fin k→Fin d→R)
    (c : Fin k→R) :
    coordinates (joinVectors A B) (Fin.addCases (fun _ : Fin m=>0) c)=coordinates B c := by
  funext j
  rw [AwgnFieldProjection.join_coordinates]
  simp only [Fin.addCases_left,Fin.addCases_right,coordinates,AwgnFieldToolkit.zero_mul,
    AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]

theorem three_distinct_labels_seven_cover {q : Nat} (hq : q=3) (i j k : Fin q)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) : ∀ a,a=i ∨ a=j ∨ a=k := by
  subst q
  intro a
  let I : Fin 3→Fin 3 := Fin.cases i (Fin.cases j (fun _=>k))
  have II : Function.Injective I := by
    intro u v
    have cases (u : Fin 3) : u=0 ∨ u=1 ∨ u=2 := by
      have h:=u.isLt
      have e:u.val=0 ∨ u.val=1 ∨ u.val=2 := by omega
      rcases e with e|e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Or.inl (Fin.ext e))
      · exact Or.inr (Or.inr (Fin.ext e))
    rcases cases u with rfl|rfl|rfl <;> rcases cases v with rfl|rfl|rfl
    all_goals first | (intro _;rfl) | (intro h;exact (ij h).elim) | (intro h;exact (ik h).elim) | (intro h;exact (jk h).elim) |
      (intro h;exact (ij h.symm).elim) | (intro h;exact (ik h.symm).elim) | (intro h;exact (jk h.symm).elim)
  obtain ⟨u,hu⟩ := fin_self_injection_surjective I II a
  have C : u.val=0 ∨ u.val=1 ∨ u.val=2 := by have T:=u.isLt;omega
  rcases C with e|e|e
  · have h : u=0 := Fin.ext e
    subst u
    exact Or.inl hu.symm
  · have h : u=1 := Fin.ext e
    subst u
    exact Or.inr (Or.inl hu.symm)
  · have h : u=2 := Fin.ext e
    subst u
    exact Or.inr (Or.inr hu.symm)

theorem FourteenthLowFamilyLabelsSevenResidual.three_tail_rank_lower {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    B.a≤(B.k i+B.k j)+B.k k := by
  classical
  let tail g := fun z : Fin (B.k g)=>v (B.A g z.succ)
  let T := joinVectors (joinVectors (tail i) (tail j)) (tail k)
  let X := fun u=>v (B.A (B.pick u).1 (B.pick u).2)
  have rep g u : ∃ c,coordinates (tail g) c=v (B.A g u) :=
    simplex_vertex_in_positive_tail_span (fun z=>v (B.A g z)) (B.l g) (B.lp g 0) (B.lz g) u
  have rep3 g : ∀ u : Fin (B.k g+1),∃ c,coordinates T c=v (B.A g u) := by
    rcases three_distinct_labels_seven_cover hq i j k ij ik jk g with h|h|h <;> subst g
    · intro u
      obtain ⟨c,h⟩ := rep i u
      refine ⟨Fin.addCases (Fin.addCases c (fun _ : Fin (B.k j)=>0)) (fun _ : Fin (B.k k)=>0),?_⟩
      calc
        _ = coordinates (joinVectors (tail i) (tail j)) (Fin.addCases c (fun _ : Fin (B.k j)=>0)) :=
          coordinate_join_left _ _ _
        _ = coordinates (tail i) c := coordinate_join_left _ _ _
        _ = _ := h
    · intro u
      obtain ⟨c,h⟩ := rep j u
      refine ⟨Fin.addCases (Fin.addCases (fun _ : Fin (B.k i)=>0) c) (fun _ : Fin (B.k k)=>0),?_⟩
      calc
        _ = coordinates (joinVectors (tail i) (tail j)) (Fin.addCases (fun _ : Fin (B.k i)=>0) c) :=
          coordinate_join_left _ _ _
        _ = coordinates (tail j) c := coordinate_join_right _ _ _
        _ = _ := h
    · intro u
      obtain ⟨c,h⟩ := rep k u
      exact ⟨Fin.addCases (fun _ : Fin (B.k i+B.k j)=>0) c,(coordinate_join_right _ _ _).trans h⟩
  let c u := Classical.choose (rep3 (B.pick u).1 (B.pick u).2)
  exact independent_rank_of_represented_rows X T B.ei c
    (fun u=>Classical.choose_spec (rep3 (B.pick u).1 (B.pick u).2))

theorem FourteenthLowFamilyLabelsSevenResidual.three_tail_rank_exact {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (count : base.length=h+f) (hq : B.q=3)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    (B.k i+B.k j)+B.k k=B.a := by
  have a := B.three_tail_rank_lower hq i j k ij ik jk
  have b := B.three_tail_rank_upper count i j k ij ik jk
  have c := B.height_count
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
