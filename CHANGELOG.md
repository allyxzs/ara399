# Changelog

## 1.0.0 — 2026-12-13

- Primeira e última versão do ARA 399, agente de tipos homotópicos e
  fundamentos em Idris 2 — o agente que encerra a família ARA
  (382–399 fecham a série).
- Grupoide de caminhos completo e provado: inverso, composição, ap,
  leis de unidade, inverso e associatividade, e a indução de
  caminhos (J) como eliminador explícito.
- Transporte ao longo de caminhos com as suas leis provadas, sobre a
  família concreta `Vect n Bool`.
- Equivalências de tipos: Bool ≃ Bool via `not` (provado, e provado
  distinto da identidade), contagem finita de equivalências
  Bool ≃ Bool (2) e Fin n ≃ Fin n (n!, enumerado), idParaEquiv
  provado e a univalência geral rotulada honestamente como axioma.
- O círculo: π₁(S¹) = ℤ, graus e a cobertura dupla com transporte
  que troca de folha a cada volta (composição provada por indução).
- Esferas combinatórias: f-vetores da fronteira do simplex,
  χ(Sⁿ) = 1 + (-1)ⁿ calculado e números de Betti.
- Níveis de truncamento: Unit proposição e contrátil, Bool não é
  proposição, singleton contrátil e o teorema de Hedberg provados
  (Bool e Nat são conjuntos); grafos com π₀ e posto de π₁.
- CLI, página em estilo de placa de museu (latão gravado sobre
  madeira escura) e API JSON em 127.0.0.1:3990.
- 80 verificações internas em Idris 2 (provas conferidas pelo
  verificador de tipos na compilação) e testes de integração.
