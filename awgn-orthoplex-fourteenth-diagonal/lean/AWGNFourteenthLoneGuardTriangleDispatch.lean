import AWGNFourteenthLoneGuardTriangleClosed
import AWGNFourteenthThreeTailRankExact
import AWGNFourteenthThreeLowPureRoutesSevenResidual
import AWGNTwelfthRankThreeTwoGuardsAfterOpposed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors finSum)

private theorem fin3_cases : ∀ l : Fin 3,l=0 ∨ l=1 ∨ l=2 := by decide

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_lone_guard_triangle_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3) (hb : B.b=1) (count : base.length=h+f) (hh : h=7)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    {z : Nat} (E : Fin z→Fin B.q) (Ei : Function.Injective E) (Ez : ∀ i,(P.cov (E i)).pk.weight=0)
    (I : Fin 3→Fin (B.b+z)) (Ii : Function.Injective I) (c : Fin 3→R) (cp : ∀ i,0<c i)
    (d : Fin B.b) (l : Fin 3) (lg : I l=Fin.castAdd z d)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let D := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
    coordinates (fun i=>D (I i)) c=(fun _=>0) →
    (∀ i,CoordinateIndependent (fun j=>D (I (omitFamilyIndex i j)))) →
    Nonempty (TwoMacroSubtargetWitness base Z B.F f) ∨ OneMacroTerminalSevenResidual base Z B.F f := by
  intro D cz bas
  let u := omitFamilyIndex l
  have ui : Function.Injective u := omitFamilyIndex_inj l
  have un a : u a≠l := omitFamilyIndex_not l a
  have isMacro a : ∃ b,I (u a)=Fin.natAdd B.b b := by
    have test (q : Fin (B.b+z)) : I (u a)=q→∃ b,I (u a)=Fin.natAdd B.b b := by
      refine Fin.addCases (motive:=fun q=>I (u a)=q→∃ b,I (u a)=Fin.natAdd B.b b) ?_ ?_ q
      · intro d' eq
        by_cases de : d'=d
        · subst d'
          exact (un a (Ii (eq.trans lg.symm))).elim
        · have eq' : d'=d := Fin.ext (by have n:=d'.isLt;have m:=d.isLt;omega)
          exact (de eq').elim
      · intro j eq
        exact ⟨j,eq⟩
    exact test _ rfl
  obtain ⟨i,ia⟩ := isMacro 0
  obtain ⟨j,ja⟩ := isMacro 1
  have uv : u 0≠u 1 := fun e=>(by decide : (0:Fin 2)≠1) (ui e)
  have ij : E i≠E j := fun eq=>uv (Ii (ia.trans ((congrArg (Fin.natAdd B.b) (Ei eq)).trans ja.symm)))
  let perm : Fin 3→Fin 3 := Fin.cases (u 0) (Fin.cases (u 1) (fun _ : Fin 1=>l))
  have Kval : perm 0=u 0 ∧ perm 1=u 1 ∧ perm 2=l := ⟨rfl,rfl,rfl⟩
  have Ki : Function.Injective perm := by
    intro a b h
    rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl
    all_goals first | rfl | exact (uv h).elim | exact (uv h.symm).elim |
      exact (un 0 h).elim | exact (un 0 h.symm).elim | exact (un 1 h).elim | exact (un 1 h.symm).elim
  obtain ⟨c',c'p,c'z,c'I⟩ := positive_circuit_reindex (fun i=>D (I i)) c cp cz bas perm Ki
  have row0 : D (I (perm 0))=(P.cov (E i)).pk.val := by
    rw [Kval.1,ia]
    simp only [D,joinVectors,Fin.addCases_right]
  have row1 : D (I (perm 1))=(P.cov (E j)).pk.val := by
    rw [Kval.2.1,ja]
    simp only [D,joinVectors,Fin.addCases_right]
  have row2 : D (I (perm 2))=v (B.D d) := by
    rw [Kval.2.2,lg]
    simp only [D,joinVectors,Fin.addCases_left]
  have tri : PositiveTripleCancellation (P.cov (E i)).pk.val (P.cov (E j)).pk.val (v (B.D d)) := by
    refine ⟨c' 0,c' 1,c' 2,c'p 0,c'p 1,c'p 2,fun a=>?_⟩
    have h := congrFun c'z a
    change finSum (fun k=>c' k*D (I (perm k)) a)=0 at h
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
    change c' 0*D (I (perm 0)) a+(c' 1*D (I (perm 1)) a+c' 2*D (I (perm 2)) a)=0 at h
    rw [row0,row1,row2] at h
    grind only
  have bases : (fun a : Fin 2=>D (I (perm a.succ)))=
      Fin.cases (P.cov (E j)).pk.val (fun _ : Fin 1=>v (B.D d)) := by
    funext a
    refine Fin.cases (motive:=fun a=>D (I (perm a.succ))=Fin.cases
      (motive:=fun _=>Fin (n+7)→R) (P.cov (E j)).pk.val (fun _ : Fin 1=>v (B.D d)) a) row1 ?_ a
    intro a
    have eq : a.succ.succ=(2:Fin 3) := by
      rw [Subsingleton.elim a (0:Fin 1)]
      rfl
    rw [eq,row2]
    rfl
  have ind : CoordinateIndependent (Fin.cases (P.cov (E j)).pk.val (fun _ : Fin 1=>v (B.D d))) := bases ▸ c'I
  let p := E i
  let q := E j
  obtain ⟨k,kp,kq⟩ := find_third_fin_of_size_threeSevenResidual hq p q ij
  have rc := B.three_tail_rank_upper count p q k ij (Ne.symm kp) (Ne.symm kq)
  have rank : (B.k p+B.k q)+B.k k=3 := by
    have P0:=B.kpos p;have P1:=B.kpos q;have P2:=B.kpos k
    omega
  exact B.rank_three_lone_guard_triangle_terminal P p q k ij (Ne.symm kp) (Ne.symm kq)
    rank d (Ez i) (Ez j) tri ind K0 sp y yl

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
