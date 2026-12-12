import DirectionClasses

namespace EquilateralChord.CanonicalLabels
open Lean.Grind Std A401089 LiteralGeometry DirectionClasses ComplexPair SupportFourier
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {k : Nat} (F : FinePhase R k)

def cycles (a b c : ComplexPair R) : List (ComplexPair R × ComplexPair R × ComplexPair R) :=
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

def LabeledEdge (t : Int) (a b : ComplexPair R) : Prop :=
  ∃ e : Int, 0<e ∧ e<6*(k:Int) ∧ t%2=e%2 ∧ F.OnChord t e a ∧ F.OnChord t e b

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem labeled_swap (t : Int) {a b : ComplexPair R} (h : LabeledEdge F t a b) :
    LabeledEdge F t b a := by
  obtain ⟨e,A,B,C,D,E⟩ := h
  exact ⟨e,A,B,C,E,D⟩

theorem relabel (s t : Int) {a b : ComplexPair R}
    (h : s%(6*(k:Int))=t%(6*(k:Int))) (l : LabeledEdge F t a b) :
    LabeledEdge F s a b := by
  obtain ⟨e,A,B,C,D,E⟩ := l
  exact F.reorient_chord s t e a b h ⟨A,B⟩ C D E

theorem mod_step (k : Nat) (i : Int) (hk : 0<k) :
    let s := i%(2*(k:Int))
    let M : Int := 6*k
    0≤s ∧ s<2*(k:Int) ∧
      ((i%M=s%M ∧ (i+4*k)%M=(s+4*k)%M ∧ (i+8*k)%M=(s+8*k)%M) ∨
       (i%M=(s+4*k)%M ∧ (i+4*k)%M=(s+8*k)%M ∧ (i+8*k)%M=s%M) ∨
       (i%M=(s+8*k)%M ∧ (i+4*k)%M=s%M ∧ (i+8*k)%M=(s+4*k)%M)) := by
  dsimp only
  let s := i%(2*(k:Int))
  let d := i/(2*(k:Int))
  let M := 6*(k:Int)
  change 0≤s ∧ s<2*(k:Int) ∧
    ((i%M=s%M ∧ (i+4*k)%M=(s+4*k)%M ∧ (i+8*k)%M=(s+8*k)%M) ∨
     (i%M=(s+4*k)%M ∧ (i+4*k)%M=(s+8*k)%M ∧ (i+8*k)%M=s%M) ∨
     (i%M=(s+8*k)%M ∧ (i+4*k)%M=s%M ∧ (i+8*k)%M=(s+4*k)%M))
  have s0 : 0≤s := Int.emod_nonneg _ (by omega)
  have s1 : s<2*(k:Int) := Int.emod_lt_of_pos _ (by omega)
  have I : i=s+(2*(k:Int))*d := (Int.emod_add_mul_ediv i _).symm
  have H := Int.emod_add_mul_ediv d 3
  let r := d/3
  have E (a b : Int) (m : Int) (he : a=b+M*m) : a%M=b%M := by
    rw [he,Int.add_mul_emod_self_left]
  refine ⟨s0,s1,?_⟩
  have h3 : d%3=0∨d%3=1∨d%3=2 := by omega
  rcases h3 with D|D|D
  · have W : d=3*r := by dsimp [r]; omega
    exact Or.inl ⟨E _ _ r (by unfold M; rw [I,W]; grind),
      E _ _ r (by unfold M; rw [I,W]; grind),E _ _ r (by unfold M; rw [I,W]; grind)⟩
  · have W : d=3*r+1 := by dsimp [r]; omega
    apply Or.inr; apply Or.inr
    exact ⟨E _ _ (r-1) (by unfold M; rw [I,W]; grind),
      E _ _ (r+1) (by unfold M; rw [I,W]; grind),
      E _ _ (r+1) (by unfold M; rw [I,W]; grind)⟩
  · have W : d=3*r+2 := by dsimp [r]; omega
    apply Or.inr; apply Or.inl
    exact ⟨E _ _ r (by unfold M; rw [I,W]; grind),
      E _ _ r (by unfold M; rw [I,W]; grind),
      E _ _ (r+2) (by unfold M; rw [I,W]; grind)⟩

theorem literal_canonical (a b c : ComplexPair R) (h : F.Literal a b c) :
    ∃ (s : Nat) (A B C : ComplexPair R), s<2*k ∧ (A,B,C)∈cycles a b c ∧
      LabeledEdge F s A B ∧ LabeledEdge F ((s:Int)+4*k) B C ∧ LabeledEdge F ((s:Int)+8*k) C A := by
  obtain ⟨nab,nbc,nca,h1,h2,ab,bc,ca⟩ := h
  obtain ⟨i,e,e1,e2,ep,ea,eb⟩ := F.edge_labels a b ab
  obtain ⟨j,f,f1,f2,fp,fc,fa⟩ := F.edge_labels c a ca
  obtain ⟨l,g,g1,g2,gp,gb,gc⟩ := F.edge_labels b c bc
  have d : b-a≠0 := fun h=>nab (by grind)
  have ra := F.chord_edge i e a b ea eb
  have rb := F.chord_edge j f a c fa fc
  have rc := F.chord_edge l g b c gb gc
  have steps := normal_labels_of_equal_sides F a b c i j l d h1.symm (by
    rw [show c-a-(b-a)=c-b by grind]; exact h2.symm) ra rb rc
  let q := i%(2*(k:Int))
  let s : Nat := q.toNat
  have M := mod_step k i F.posK
  change 0≤q ∧ q<2*(k:Int) ∧ _ at M
  have Sq : (s:Int)=q := by dsimp [s]; omega
  have sk : s<2*k := by omega
  let X : LabeledEdge F i a b := ⟨e,e1,e2,ep,ea,eb⟩
  let Y : LabeledEdge F j c a := ⟨f,f1,f2,fp,fc,fa⟩
  let Z : LabeledEdge F l b c := ⟨g,g1,g2,gp,gb,gc⟩
  rcases steps with ⟨J,L⟩|⟨J,L⟩ <;> rcases M.2.2 with ⟨I,T,U⟩|⟨I,T,U⟩|⟨I,T,U⟩
  · refine ⟨s,b,a,c,sk,by simp [cycles],?_,?_,?_⟩
    · exact relabel F _ i (by rw [Sq,I]) (labeled_swap F _ X)
    · exact relabel F _ j (by rw [Sq,J,T]) (labeled_swap F _ Y)
    · exact relabel F _ l (by rw [Sq,L,U]) (labeled_swap F _ Z)
  · refine ⟨s,c,b,a,sk,by simp [cycles],?_,?_,?_⟩
    · exact relabel F _ l (by rw [Sq,L,U]) (labeled_swap F _ Z)
    · exact relabel F _ i (by rw [Sq,I]) (labeled_swap F _ X)
    · exact relabel F _ j (by rw [Sq,J,T]) (labeled_swap F _ Y)
  · refine ⟨s,a,c,b,sk,by simp [cycles],?_,?_,?_⟩
    · exact relabel F _ j (by rw [Sq,J,T]) (labeled_swap F _ Y)
    · exact relabel F _ l (by rw [Sq,L,U]) (labeled_swap F _ Z)
    · exact relabel F _ i (by rw [Sq,I]) (labeled_swap F _ X)
  · refine ⟨s,a,b,c,sk,by simp [cycles],?_,?_,?_⟩
    · exact relabel F _ i (by rw [Sq,I]) X
    · exact relabel F _ l (by rw [Sq,L,T]) Z
    · exact relabel F _ j (by rw [Sq,J,U]) Y
  · refine ⟨s,c,a,b,sk,by simp [cycles],?_,?_,?_⟩
    · exact relabel F _ j (by rw [Sq,J,U]) Y
    · exact relabel F _ i (by rw [Sq,I]) X
    · exact relabel F _ l (by rw [Sq,L,T]) Z
  · refine ⟨s,b,c,a,sk,by simp [cycles],?_,?_,?_⟩
    · exact relabel F _ l (by rw [Sq,L,T]) Z
    · exact relabel F _ j (by rw [Sq,J,U]) Y
    · exact relabel F _ i (by rw [Sq,I]) X

end EquilateralChord.CanonicalLabels
