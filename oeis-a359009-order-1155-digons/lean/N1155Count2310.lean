import N1155RotateArrangement

namespace N1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
open Lean.Grind AwgnCompletion IntCap A359Topology
local notation "R" => RatCompletion

abbrev OrbitTag := Fin 1155 × Bool
def phaseIndex (t : OrbitTag) : Nat := if t.2 then t.1.val+22 else t.1.val

noncomputable def orbitFaces (a : Point R) (u : a.normSq=1) (d : (frame a).normSq≠0)
    (t : OrbitTag) : PlaneSet :=
  (orbitHomeo a (phaseIndex t) t.2 u d).image (data a).inside

def labelsTag (t : OrbitTag) : (Nat×Nat)×(Nat×Nat) :=
  (labelAct (phaseIndex t) t.2 0 22,labelAct (phaseIndex t) t.2 214 1153)

theorem labelsTag_chart (t : OrbitTag) :
    labelsTag t = if t.2 then DigonCanonicalOrbits1155.liftB t.1.val else DigonCanonicalOrbits1155.liftA t.1.val := by
  obtain ⟨k,f⟩ := t
  cases f
  · simpa [labelsTag,labelAct,phaseIndex,DigonCanonicalOrbits1155.chord,SymIx,Nat.mod_mod] using
    lifted_labels k.val false k.isLt
  · simpa [labelsTag,labelAct,phaseIndex,DigonCanonicalOrbits1155.chord,SymIx,Nat.mod_mod] using
    lifted_labels k.val true k.isLt

theorem labelsTag_injective : Function.Injective labelsTag := by
  rintro ⟨k,f⟩ ⟨l,g⟩ h
  rw [labelsTag_chart,labelsTag_chart] at h
  cases f <;> cases g
  all_goals
    simp only [Bool.false_eq_true,ite_false,ite_true] at h
    have h₁ := congrArg Prod.fst h
    have e : k.val=l.val := DigonCanonicalOrbits1155.rotate_short_injective k.isLt l.isLt h₁
    have ee : k=l := Fin.ext e
    subst l
  · rfl
  · exact False.elim (DigonCanonicalOrbits1155.different_long_chords k.isLt (show DigonCanonicalOrbits1155.rotate 214 1153 k.val=DigonCanonicalOrbits1155.rotate 24 963 k.val from congrArg Prod.snd h))
  · exact False.elim (DigonCanonicalOrbits1155.different_long_chords k.isLt (show DigonCanonicalOrbits1155.rotate 214 1153 k.val=DigonCanonicalOrbits1155.rotate 24 963 k.val from (congrArg Prod.snd h).symm))
  · rfl

def cycLength (p : Nat×Nat) : Nat :=
  min (p.2-p.1) (1155-(p.2-p.1))

theorem rotate_length (i j k : Nat) (hi : i<1155) (hj : j<1155) (hij : i<j) (_hk : k<1155) :
    cycLength (DigonCanonicalOrbits1155.rotate i j k)=min (j-i) (1155-(j-i)) := by
  unfold cycLength DigonCanonicalOrbits1155.rotate DigonCanonicalOrbits1155.chord
  dsimp only
  omega

theorem tags_lengths (t : OrbitTag) :
    cycLength (labelsTag t).1=22 ∧ cycLength (labelsTag t).2=216 := by
  rw [labelsTag_chart]
  obtain ⟨k,f⟩ := t
  cases f
  · exact ⟨rotate_length 0 22 k.val (by decide) (by decide) (by decide) k.isLt,
      rotate_length 214 1153 k.val (by decide) (by decide) (by decide) k.isLt⟩
  · exact ⟨rotate_length 0 22 k.val (by decide) (by decide) (by decide) k.isLt,
      rotate_length 24 963 k.val (by decide) (by decide) (by decide) k.isLt⟩

theorem only_seed_labels_on_frontier (a p : Point R)
    (clear : ∀ p,(data a).insideClosed p→¬ OtherOnChart a p)
    (h : FrontierOf (data a).inside p) (i j : Nat) (hij : IsLabel i j)
    (z : chartPower a i j p=0) : (i,j)=(0,22) ∨ (i,j)=(214,1153) := by
  have hcl := weak_of_limit (data a) p ((seqClosure_iff_boxClosure _ _).mpr h.1)
  by_cases A : (i,j)=(0,22)
  · exact Or.inl A
  · by_cases B : (i,j)=(214,1153)
    · exact Or.inr B
    · exact False.elim (clear p hcl ⟨i,j,hij.1,hij.2,A,B,z⟩)

theorem frame_ne_zero (a : Point R) (hc : Admissible (data a)) : (frame a).normSq≠0 := by
  have h : 0<(frame a).normSq := hc.dpos
  grind

theorem orbitFaces_injective (a : Point R) (u : a.normSq=1) (ord : a.cpow 1155=Point.one)
    (hc : Admissible (data a)) (clear : ∀ p,(data a).insideClosed p→¬OtherOnChart a p) :
    Function.Injective (orbitFaces a u (frame_ne_zero a hc)) := by
  let d : (frame a).normSq≠0 := frame_ne_zero a hc
  intro t s h
  change orbitFaces a u d t=orbitFaces a u d s at h
  let C := (data a).inside
  let T := orbitHomeo a (phaseIndex t) t.2 u d
  let U := orbitHomeo a (phaseIndex s) s.2 u d
  change T.image C=U.image C at h
  have mapLabel (i j : Nat) (hij : IsLabel i j) (p : Point R) (hp : FrontierOf C p)
      (zero : chartPower a i j p=0) :
      labelAct (phaseIndex t) t.2 i j = (labelsTag s).1 ∨
      labelAct (phaseIndex t) t.2 i j = (labelsTag s).2 := by
    let l := labelAct (phaseIndex t) t.2 i j
    have hl : IsLabel l.1 l.2 := labelAct_label _ _ hij
    have hv : FrontierOf (T.image C) (T.to p) := (T.frontier_image C p).mpr hp
    rw [h] at hv
    let q := U.inv (T.to p)
    have e : U.to q=T.to p := U.ti _
    rw [← e] at hv
    have fq := (U.frontier_image C q).mp hv
    obtain ⟨m,n,mn,hmn⟩ := labelAct_surj (phaseIndex s) s.2 hl
    have mi : m<1155 := by have := mn.1;have := mn.2;omega
    have ii : i<1155 := by have := hij.1;have := hij.2;omega
    have x := orbit_power a u ord d (phaseIndex t) t.2 i j ii hij.2 p
    have y := orbit_power a u ord d (phaseIndex s) s.2 m n mi mn.2 q
    change chartPower a l.1 l.2 (T.to p)=chartPower a i j p at x
    change chartPower a (labelAct (phaseIndex s) s.2 m n).1
      (labelAct (phaseIndex s) s.2 m n).2 (U.to q)=chartPower a m n q at y
    rw [hmn,e,x,zero] at y
    rcases only_seed_labels_on_frontier a q clear fq m n mn y.symm with a|b
    · cases a;exact Or.inl hmn.symm
    · cases b;exact Or.inr hmn.symm
  let p₁ : Point R := ⟨(data a).left 0,0⟩
  let p₂ : Point R := ⟨(data a).right 0,0⟩
  have hp₁ : (data a).smallArc p₁ := ⟨by have := hc.hpos;grind,rfl⟩
  have hp₂ : (data a).largeArc p₂ := ⟨by have := hc.hpos;grind,rfl⟩
  have F₁ := (smallArc_frontier (data a) hc p₁ hp₁).1
  have F₂ := (largeArc_frontier (data a) hc p₂ hp₂).1
  have front1 : FrontierOf C p₁ := ⟨(seqClosure_iff_boxClosure _ _).mp F₁.1,F₁.2⟩
  have front2 : FrontierOf C p₂ := ⟨(seqClosure_iff_boxClosure _ _).mp F₂.1,F₂.2⟩
  have z1 := mapLabel 0 22 (by unfold IsLabel;decide) p₁ front1
    ((chart_zero_iff a p₁ hc.dpos).1.mpr (small_boundary_signs (data a) hc p₁ hp₁).1)
  have z2 := mapLabel 214 1153 (by unfold IsLabel;decide) p₂ front2
    ((chart_zero_iff a p₂ hc.dpos).2.mpr (large_boundary_signs (data a) hc p₂ hp₂).1)
  change (labelsTag t).1=(labelsTag s).1∨(labelsTag t).1=(labelsTag s).2 at z1
  change (labelsTag t).2=(labelsTag s).1∨(labelsTag t).2=(labelsTag s).2 at z2
  have lt := tags_lengths t
  have ls := tags_lengths s
  apply labelsTag_injective
  apply Prod.ext
  · rcases z1 with z|z
    · exact z
    · rw [z,ls.2] at lt
      omega
  · rcases z2 with z|z
    · rw [z,ls.1] at lt
      omega
    · exact z

theorem at_least_2310_distinct_bounded_digons_1155 :
    ∃ a : Point R, a.normSq=1 ∧ a.cpow 1155=Point.one ∧
      (∀ k,0<k→k<1155→a.cpow k≠Point.one) ∧
      ∃ F : OrbitTag→PlaneSet, Function.Injective F ∧ ∀ t, GraphDigon a (F t) := by
  obtain ⟨t,l,u,unit,ord,prim⟩ := primitive_regular_witness
  let a := steer (denomT:R) t
  have H := seedBox_from_parameter t l u
  have hc := data_admissible a H
  have clear (v : Point R) : (data a).insideClosed v→¬ OtherOnChart a v := cap_clear_chart t l u unit ord v
  have d : (frame a).normSq≠0 := frame_ne_zero a hc
  have seed := seed_graph_digon t l u unit ord
  refine ⟨a,unit,ord,prim,orbitFaces a unit d,orbitFaces_injective a unit ord hc clear,?_⟩
  intro k
  exact orbitDigon a unit ord d (phaseIndex k) k.2 (data a).inside seed

#print axioms at_least_2310_distinct_bounded_digons_1155
end N1155
