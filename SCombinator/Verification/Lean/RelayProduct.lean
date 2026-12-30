import RelayDelta

/- Tables indexed from one. The zero target of the monitor is a
   forbidden edge. Input is growth parity, without an initial sample.
   Each word of a reader packs a two-bit output below its successor. -/
namespace Relay.Product
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def moves : Nat := 0x38007187c37c0dd560edd39f26bd1ab4e8cf9f3e4cd8b2e8c98b1e2c18b061c006f80bd1a0dd9772dc0b51a0d987b2bc0ad1a0d583500be01490d1a07a7b33f3a1d387625c095024c699023c6831a0c887121c085020c50101fc07c05e807890fbb52e9c9e7090fb74335a9e6890fb33ec809c00c02af5c0d69504b10b142d949e50793a454792a43e90fa6428909e4078fa30078e9e3804d80341c1190aacb832c1c1151e60983241c1110a401141e0c6830a38583181c109141c1070a202830418203040c000
def signal : Nat := 0x80000030000c000000200000000000040000000000000000000010000000000000000000000000000000000000000000000000000000000000
def small : Nat := 0x339a3c66a341a0ca693478cce6533184c86531984c4612f984be6000d7cbe01ae978885c2e114b64120168b24f2716080572b10488552a114a64120148a24522140804f27104804d26104884b251149241201208e452211880452210480432110402c0200057c3f128f47a261e088423b1d0c05e39108e06e22128d86a261a0884233190984a31108c05e22108b85a22128b05626150884229140984a27108984a221089046220088442010f8800c1e0f01c3a030107036110806804190c00c0c170b01c2a030105026070304804110800c040f0700c0c0d0601c16030102812070302004070300c04050200c040300000
def smallQ : Nat := 0x2f5cb766bd5d5a73e5d19b263c58705fbb72d58ad52950a7467cd96fdebc74e1b499d325488f161c6890a0418501f3d76e5bb566c5a3260b96203c74d992ea97ad56a5426489d2a342891a13e78e1a2a4c88f3058a12203470c16245080e143040608080
def large : Nat := 0xd66ef71b8d06f377a0d26d36198d669351a4d06633998c86632194c80180d90c64422988c248249808a5f2f110a65d2e148b64422968b248249608a572b11092552a120a64422948a244229409e48249388a4d26110924b251209244229208e44229188a442180502c32108c48412009c503f120f87a23190f076311d08c48391c09c5037120d86a23140d066271908c48311808c482f1709c502d120b05623140a852271408c48271308c48251208c4401008884202018803e0603878061d0e008221b0d0403202018602e060385806150a0080e13090182202018401e02018381a0603830060b050080e09040180e02018180a0201810060200000
def largeQ : Nat := 0x3160bd72d58dfb75e9ddb3568cf9b2e4c786fddb766bd5ad529509d05fbd76e5bcca7467cd952234b931e2c48b0e1407cf1d386cd1ab362bd6a03c70d182cad9305cb14a74aa9426488d222427ce9b284880e325ca93223078d14205890c10385040c080
def word : Nat := 0xc26100d84c201af9808c5e2f11cba4321170b6512816884592c10c8c572b11caa4321150a6472314884512810c844f2710c8c4d2611c96432112892472312084472310c84452210c844300b0482015f9004c3e1f09c7a23110f07631180e844391c08c4c371b09c6a23110d06627130c844311808c442f1708c4c2d1609c5623110a85227130a044271308c44251208c44230088442010f8800c1e0f01c3a030107036110806804190c00c0c170b01c2a030105026070304804110800c040f0700c0c0d0601c16030102812070302004070300c04050200c040300000
def wordQ : Nat := 0x305ebb6ecd7c3870e1c3870e1c3870e1bf7ae5ab15aa52ab4e8cf9b01f3d76e5bcba13a64a931e2c88d121438505fbe78e9c3668c9ab362bd6a03c74d992ead82e58a94a74aa1324448d1213e78e1a2a4c88f3058a12203470c16245080e143040608080

def atBit (q : Nat) (b : Bool) := 2*q + (if b then 1 else 0)
def index (map q : Nat) := (map >>> (7*q)) % 128
def next (q : Nat) (b : Bool) := index moves (atBit q b)
def event (q : Nat) (b : Bool) := (signal >>> (2*atBit q b)) % 4
def unit (tab q : Nat) (b : Bool) := (tab >>> (9*atBit q b)) % 512
def erase (x : Nat) := if x=3 then 0 else x

def Safe (q : Nat) := 0 < q ∧ q ≤ 113
def localCheck (q : Nat) (b : Bool) : Bool :=
  if next q b = 0 then true else decide (
    next q b ≤ 113 ∧
    unit small (index smallQ q) b = 4*index smallQ (next q b)+event q b ∧
    unit large (index largeQ q) b = 4*index largeQ (next q b)+event q b ∧
    unit word (index wordQ q) b = 4*index wordQ (next q b)+erase (event q b))
def check : Nat → Bool
  | 0 => true
  | n+1 => check n && (localCheck (n+1) false && localCheck (n+1) true)

theorem table : check 113 = true := by rfl'
theorem start : index smallQ 1=1 ∧ index largeQ 1=1 ∧ index wordQ 1=1 := by decide
theorem terminal : next 103 false = 103 ∧ next 103 true = 103 ∧
    event 103 false = 0 ∧ event 103 true = 0 := by decide

theorem checked (q : Nat) (b : Bool) (g : Safe q) : localCheck q b = true := by
  obtain ⟨p,h⟩ := g
  have aux (n) (f : check n = true) (d : q ≤ n) : localCheck q b = true := by
    induction n with
    | zero => omega
    | succ k ih =>
      rw [check,Bool.and_eq_true,Bool.and_eq_true] at f
      by_cases e : q=k+1
      · subst q; cases b
        · exact f.2.1
        · exact f.2.2
      · exact ih f.1 (by omega)
  exact aux 113 table h

def allowed : Nat → List Bool → Prop
  | _,[] => True
  | q,b::w => next q b ≠ 0 ∧ allowed (next q b) w

/-- One output symbol per input bit, including silence. -/
def read (tab : Nat) : Nat → List Bool → List Nat
  | _,[] => []
  | q,b::w => unit tab q b % 4 :: read tab (unit tab q b / 4) w
def expected : Nat → List Bool → List Nat
  | _,[] => []
  | q,b::w => event q b :: expected (next q b) w

theorem accurate (w : List Bool) (q : Nat) (s : Safe q) (h : allowed q w) :
    read small (index smallQ q) w = expected q w ∧
    read large (index largeQ q) w = expected q w ∧
    read word (index wordQ q) w = (expected q w).map erase := by
  induction w generalizing q with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b w ih =>
    rw [allowed] at h
    have d := checked q b s
    rw [localCheck,ite_eq_right h.1,decide_eq_true_eq] at d
    obtain ⟨u,i,j,k⟩ := d
    obtain ⟨r,t,y⟩ := ih (next q b) ⟨Nat.pos_of_ne_zero h.1,u⟩ h.2
    have f : event q b < 4 := Nat.mod_lt _ (by decide)
    have z : erase (event q b) < 4 := by unfold erase; split <;> omega
    have mod4 (a e : Nat) (p : e < 4) : (4*a+e)%4=e ∧ (4*a+e)/4=a := by omega
    simp only [read,expected,i,j,k,(mod4 _ _ f).1,(mod4 _ _ f).2,
      (mod4 _ _ z).1,(mod4 _ _ z).2,List.map_cons,r,t,y,and_self]

theorem agreement (w : List Bool) (h : allowed 1 w) :
    read small 1 w = read large 1 w ∧
    read word 1 w = (read small 1 w).map erase := by
  have g := accurate w 1 ⟨by decide,by decide⟩ h
  rw [start.1,start.2.1,start.2.2] at g
  exact ⟨g.1.trans g.2.1.symm,by rw [g.1,g.2.2]⟩

#print axioms Relay.Product.table
#print axioms Relay.Product.start
#print axioms Relay.Product.terminal
#print axioms Relay.Product.checked
#print axioms Relay.Product.accurate
#print axioms Relay.Product.agreement
end Relay.Product
