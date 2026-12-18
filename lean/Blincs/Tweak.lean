/-! # Counter tweaks for the twelve structured domains (spec section 2, Table 2)

Each tweak is a natural number `t` with the domain tag in bits `[57:54]` and the packed fields in
bits `[53:0]`. -/

namespace Blincs

/-- The tweak of a domain that has no fields: `dom ≪ 54`. -/
def tDom (dom : Nat) : Nat := dom <<< 54

/-- Domain 0x1 `K_MSG`. -/
def tKMsg : Nat := tDom 0x1
/-- Domain 0x2 `H_MSG_FIN`. -/
def tHMsgFin : Nat := tDom 0x2
/-- Domain 0x3 `KDF_SALT`. -/
def tKdfSalt : Nat := tDom 0x3
/-- Domain 0xC `SK_PRF`. -/
def tSkPrf : Nat := tDom 0xC

/-- Domain 0x4 `FORS_PRF`: `t_fprf(J, i, pair)`. -/
def tFprf (J i pair : Nat) : Nat := tDom 0x4 ||| (J <<< 14) ||| (i <<< 10) ||| pair

/-- Domain 0x5 `FORS_LEAF`: `t_leaf(J, i, g)`. -/
def tLeaf (J i g : Nat) : Nat := tDom 0x5 ||| (J <<< 15) ||| (i <<< 11) ||| g

/-- Domain 0x6 `FORS_NODE`: `t_fnode(J, i, h, u)`. -/
def tFnode (J i h u : Nat) : Nat := tDom 0x6 ||| (J <<< 19) ||| (i <<< 15) ||| (h <<< 11) ||| u

/-- Domain 0x7 `FORS_QUAD`: `t_fq(J, lvl, q)`. -/
def tFq (J lvl q : Nat) : Nat := tDom 0x7 ||| (J <<< 4) ||| (lvl <<< 2) ||| q

/-- Domain 0x8 `WOTS_PRF`: `t_wprf(ℓ, tree, leaf, pair)`. -/
def tWprf (l tree leaf pair : Nat) : Nat :=
  tDom 0x8 ||| (l <<< 41) ||| (tree <<< 19) ||| (leaf <<< 5) ||| pair

/-- Domain 0x9 `WOTS_CHAIN`: `t_wch(ℓ, tree, leaf, c, step)`. -/
def tWch (l tree leaf c step : Nat) : Nat :=
  tDom 0x9 ||| (l <<< 44) ||| (tree <<< 22) ||| (leaf <<< 8) ||| (c <<< 2) ||| step

/-- Domain 0xA `WOTS_QUAD`: `t_wq(ℓ, tree, leaf, lvl, q)`. -/
def tWq (l tree leaf lvl q : Nat) : Nat :=
  tDom 0xA ||| (l <<< 42) ||| (tree <<< 20) ||| (leaf <<< 6) ||| (lvl <<< 4) ||| q

/-- Domain 0xB `HT_NODE`: `t_ht(ℓ, tree, h, u)`. -/
def tHt (l tree h u : Nat) : Nat := tDom 0xB ||| (l <<< 40) ||| (tree <<< 18) ||| (h <<< 14) ||| u

end Blincs
