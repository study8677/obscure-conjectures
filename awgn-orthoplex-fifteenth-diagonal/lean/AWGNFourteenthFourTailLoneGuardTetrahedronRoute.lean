import AWGNFourteenthRankFourGuardTetrahedronWithRetained
import AWGNFourteenthFourTailGuardNoExteriorSpace
import AWGNFourteenthFourTailRankExact
import AWGNFourteenthRankFourLoneGuardTriangleDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors finSum)

private theorem tetra_unused_cover {q : Nat} (hq : q=4) (J : Fin 3→Fin q) :
    ∃ l,∀ a,l≠J a := by
  subst q
  have H : ∀ i j k : Fin 4,∃ l,l≠i ∧ l≠j ∧ l≠k := by decide
  obtain ⟨l,h0,h1,h2⟩ := H (J 0) (J 1) (J 2)
  refine ⟨l,?_⟩
  intro a
  rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.four_tail_lone_guard_tetrahedron_route {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=4) (hb : B.b=1) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (I : Fin 4→Fin (B.q+(B.b+f))) (Ii : Function.Injective I) (c : Fin 4→R) (cp : ∀ i,0<c i)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    (∀ a,g (I a)=0) →
    coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ i,CoordinateIndependent (fun j=>V (I (omitFamilyIndex i j)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) := by
  intro V g Iz cz bas ext
  classical
  have split (x : Fin (B.q+(B.b+f))) (xz : g x=0) :
      (∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨
      (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d)) := by
    revert xz
    refine Fin.addCases (motive:=fun x=>g x=0→
      (∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨ (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ x
    · exact fun i _=>Or.inl ⟨i,rfl⟩
    · intro a
      refine Fin.addCases (motive:=fun a=>g (Fin.natAdd B.q a)=0→
        (∃ i : Fin B.q,Fin.natAdd B.q a=Fin.castAdd (B.b+f) i) ∨
        (∃ d : Fin B.b,Fin.natAdd B.q a=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ a
      · exact fun d _=>Or.inr ⟨d,rfl⟩
      · intro b eq
        have bad : (1:R)=0 := by simpa only [g,Fin.addCases_right] using eq
        grind only
  have cov_guard (i : Fin B.q) (d : Fin B.b) :
      Fin.castAdd (B.b+f) i≠Fin.natAdd B.q (Fin.castAdd f d) := by
    intro eq
    have e := congrArg Fin.val eq
    change i.val=B.q+d.val at e
    have hh := i.isLt
    omega
  by_cases has : ∃ l : Fin 4,∃ d : Fin B.b,I l=Fin.natAdd B.q (Fin.castAdd f d)
  · obtain ⟨l,d,lg⟩ := has
    let u := omitFamilyIndex l
    have un a : u a≠l := omitFamilyIndex_not l a
    have isMacro a : ∃ b,I (u a)=Fin.castAdd (B.b+f) b := by
      rcases split (I (u a)) (Iz (u a)) with m|⟨d',eq⟩
      · exact m
      · have eq' : d'=d := Fin.ext (by have n:=d'.isLt;have m:=d.isLt;omega)
        subst d'
        exact (un a (Ii (eq.trans lg.symm))).elim
    let J a := Classical.choose (isMacro a)
    have je a : I (u a)=Fin.castAdd (B.b+f) (J a) := Classical.choose_spec (isMacro a)
    have Ji : Function.Injective J := fun a b e=>omitFamilyIndex_inj l (Ii
      ((je a).trans ((congrArg (Fin.castAdd (B.b+f)) e).trans (je b).symm)))
    let perm : Fin 4→Fin 4 := Fin.addCases (m:=3) (n:=1) (motive:=fun _=>Fin 4) u (fun _=>l)
    have Ki : Function.Injective perm := fin_join_injective_disjoint _ _
      (omitFamilyIndex_inj l) (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>un a)
    have pu a : perm (Fin.castAdd 1 a)=u a := Fin.addCases_left a
    have pl : perm 3=l := by
      have e : (3:Fin 4)=Fin.natAdd 3 (0:Fin 1) := rfl
      rw [e]
      exact Fin.addCases_right _
    obtain ⟨c',c'p,c'z,c'I⟩ := positive_circuit_reindex (fun a=>V (I a)) c cp cz bas perm Ki
    let C : Fin 4→Fin (n+7)→R := Fin.cases (P.cov (J 0)).pk.val
      (Fin.cases (P.cov (J 1)).pk.val (Fin.cases (P.cov (J 2)).pk.val (fun _ : Fin 1=>v (B.D d))))
    have rows a : V (I (perm a))=C a := by
      refine Fin.addCases (m:=3) (n:=1) (motive:=fun a=>V (I (perm a))=C a) ?_ ?_ a
      · intro a
        rw [pu,je]
        simp only [V,Fin.addCases_left]
        rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl <;> rfl
      · intro a
        have e : Fin.natAdd 3 a=(3:Fin 4) := Fin.ext (by
          have h:=a.isLt
          change 3+a.val=3
          omega)
        rw [e,pl,lg]
        simp only [V,Fin.addCases_right,Fin.addCases_left]
        rfl
    have balance : coordinates C c'=(fun _=>0) := (funext rows) ▸ c'z
    have ind : CoordinateIndependent (fun a : Fin 3=>C a.succ) :=
      (funext (fun a : Fin 3=>rows a.succ)) ▸ c'I
    have wz a : (P.cov (J a)).pk.weight=0 := by simpa only [je,g,Fin.addCases_left] using Iz (u a)
    obtain ⟨z,zi⟩ := tetra_unused_cover hq J
    have rk := (B.four_tail_rank_exact hq count (J 0) (J 1) (J 2) z
      (fun h=>(by decide : (0:Fin 3)≠1) (Ji h)) (fun h=>(by decide : (0:Fin 3)≠2) (Ji h))
      (Ne.symm (zi 0)) (fun h=>(by decide : (1:Fin 3)≠2) (Ji h)) (Ne.symm (zi 1)) (Ne.symm (zi 2))).trans ha
    have no a : I a≠Fin.castAdd (B.b+f) z := by
      have nto : ∀ a : Fin 4,∃ b,perm b=a := by
        intro a
        rcases omitFamilyIndex_covers l a with h|⟨b,h⟩
        · exact ⟨3,pl.trans (by first | exact h | exact h.symm)⟩
        · exact ⟨Fin.castAdd 1 b,(pu b).trans (by first | exact h | exact h.symm)⟩
      obtain ⟨b,be⟩ := nto a
      rw [←be]
      refine Fin.addCases (m:=3) (n:=1) (motive:=fun b=>I (perm b)≠Fin.castAdd (B.b+f) z) ?_ ?_ b
      · intro b eq
        rw [pu,je] at eq
        have ev := congrArg (fun a : Fin (B.q+(B.b+f))=>a.val) eq
        exact zi b (Fin.ext ev.symm)
      · intro b
        have e : Fin.natAdd 3 b=(3:Fin 4) := Fin.ext (by
          have hb:=b.isLt
          change 3+b.val=3
          omega)
        rw [e,pl,lg]
        exact Ne.symm (cov_guard z d)
    have ort a : dot (C a) (P.cov z).pk.val=0 :=
      (by simpa only [rows,V,Fin.addCases_left] using ext (Fin.castAdd (B.b+f) z) no (perm a))
    exact B.rank_four_guard_tetrahedron_with_retained P J Ji wz d c' c'p balance ind z zi ort rk K0 sp y yl
  · have M a : ∃ k : Fin B.q,I a=Fin.castAdd (B.b+f) k := by
      rcases split (I a) (Iz a) with ok|⟨d,eq⟩
      · exact ok
      · exact (has ⟨a,d,eq⟩).elim
    let p a := Classical.choose (M a)
    have pe a : I a=Fin.castAdd (B.b+f) (p a) := Classical.choose_spec (M a)
    have pv a : V (I a)=(P.cov (p a)).pk.val := by simp only [pe,V,Fin.addCases_left]
    let d : Fin B.b := Fin.cast hb.symm 0
    let J := fun a : Fin 3=>p (omitFamilyIndex (0:Fin 4) a)
    have Ji : CoordinateIndependent (fun a=>(P.cov (J a)).pk.val) := by
      simpa only [pv,J] using bas 0
    have ort a : dot (P.cov (J a)).pk.val (v (B.D d))=0 := by
      have no i : I i≠Fin.natAdd B.q (Fin.castAdd f d) := fun eq=>has ⟨i,d,eq⟩
      simpa only [pv,V,Fin.addCases_right,Fin.addCases_left,J] using
        ext (Fin.natAdd B.q (Fin.castAdd f d)) no (omitFamilyIndex (0:Fin 4) a)
    exact (B.four_tail_guard_no_exterior_space ha P y yl J Ji d ort).elim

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
