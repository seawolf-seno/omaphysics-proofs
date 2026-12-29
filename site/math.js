// Lean's text -> what a physics teacher would write. Shared by the page and the class tool.
const GREEK = { alpha: "α", mu: "μ", theta: "θ", rho: "ρ", tau: "τ", omega: "ω", phi: "φ" };
const SUP = { 0: "⁰", 1: "¹", 2: "²", 3: "³", 4: "⁴", 5: "⁵", 6: "⁶", 7: "⁷", 8: "⁸", 9: "⁹" };
const SUB = { 0: "₀", 1: "₁", 2: "₂", 3: "₃", 4: "₄" };

export function pretty(text) {
  return text
    .replace(/OmaphysicsProofs\.|Q\.\w+\./g, "")
    .replace(/Real\.pi/g, "π").replace(/Real\./g, "")
    .replace(/∀ \(([^:)]+) : ℝ\)/g, "for every $1")
    .replace(/\b1 \/ 2 \* /g, "½ · ")
    .replace(/ \^ (\d+)/g, (_, d) => [...d].map((c) => SUP[c]).join(""))
    .replace(/ \* /g, " · ").replace(/ ∧ /g, " and ").replace(/ → /g, " ⇒ ")
    .replace(/\b([a-zA-Z]{1,2})(\d)\b/g, (_, a, d) => a + (SUB[d] || d))
    .replace(/\b[a-z]+\b/g, (w) => GREEK[w] || w)
    .replace(/-/g, "−");
}
