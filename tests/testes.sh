#!/bin/sh
# Testes de integração do ARA 399.
set -eu
cd "$(dirname "$0")/.."
falhas=0
total=0
conferir() {
    total=$((total + 1))
    if [ "$1" = "$2" ]; then
        :
    else
        falhas=$((falhas + 1))
        echo "FALHOU: $3 (esperado [$2], obtido [$1])"
    fi
}
contem() {
    total=$((total + 1))
    case "$1" in
        *"$2"*) : ;;
        *) falhas=$((falhas + 1)); echo "FALHOU: $3 não contém [$2]" ;;
    esac
}

conferir "$(./bin/ara399 --version)" "ARA 399 1.0.0" "versão"
demo=$(./bin/ara399 demo)
contem "$demo" "Igualdade é caminho" "demo slogan"
contem "$demo" "Último objeto da vitrine" "demo encerramento"
contem "$demo" "compor p (inverso p) = refl" "demo grupoide"
contem "$demo" "transporte P refl [True, False] = [True, False]" "demo transporte"
contem "$demo" "equivalências Bool ≃ Bool: 2" "demo equivs Bool"
contem "$demo" "Fin 4: 24" "demo equivs Fin 4"
contem "$demo" "Univalência — AXIOMA" "demo univalência honesta"
contem "$demo" "loop^1: True -> False" "demo cobertura"
contem "$demo" "loop^2: True -> True" "demo cobertura 2"
contem "$demo" "χ(Sⁿ) = 1 + (-1)^n; para n = 0..6: 2, 0, 2, 0, 2, 0, 2" "demo chi"
contem "$demo" "f-vetor [5, 10, 10, 5], χ = 0" "demo S3"
contem "$demo" "Teorema de Hedberg, provado aqui" "demo Hedberg"
contem "$demo" "figura-oito: π₀ = 1, posto de π₁ = 2" "demo figura-oito"
contem "$demo" "K4:          π₀ = 1, posto de π₁ = 3" "demo K4"
contem "$(./bin/ara399 caminhos)" "Indução de caminhos (J)" "caminhos"
contem "$(./bin/ara399 transporte)" "lei de Leibniz" "transporte"
contem "$(./bin/ara399 equivalencias 4)" "Fin 4: 24 equivalências" "equivalencias 4"
contem "$(./bin/ara399 circulo)" "π₁(S¹) = ℤ" "circulo"
contem "$(./bin/ara399 esferas 2)" "f-vetor [4, 6, 4], χ = 2" "esferas 2"
contem "$(./bin/ara399 niveis)" "singleton (y ** x = y) é contrátil" "niveis"
contem "$(./bin/ara399 api resumo)" '"linguagem":"Idris 2"' "api resumo"
contem "$(./bin/ara399 api resumo)" '"ultimo_da_familia":true' "api último"
contem "$(./bin/ara399 api equivalencias 4)" '"equivs_fin_n":24' "api equivs"
contem "$(./bin/ara399 api esferas 3)" '"chi":0' "api esferas"
contem "$(./bin/ara399 api circulo)" '"loop2_vezes_loop_menos3":-1' "api circulo"
contem "$(./bin/ara399 pagina)" "Último objeto da vitrine" "página"
contem "$(./bin/ara399 ajuda)" "grafico" "ajuda"

# grafico.svg gerado pelo núcleo deve ser byte-idêntico ao versionado
./bin/ara399 grafico > /tmp/ara399-grafico-teste.svg
total=$((total + 1))
if ! cmp -s /tmp/ara399-grafico-teste.svg assets/grafico.svg; then
    falhas=$((falhas + 1)); echo "FALHOU: grafico.svg difere do gerado"
fi

# testes internos em Idris 2 (provas + valores)
./bin/ara399 testes > /tmp/ara399-testes-teste.txt
contem "$(cat /tmp/ara399-testes-teste.txt)" "passaram" "testes Idris"
total=$((total + 1))
if grep -q "FALHOU" /tmp/ara399-testes-teste.txt; then
    falhas=$((falhas + 1)); echo "FALHOU: testes internos com falhas"
fi

echo "Integração: $((total - falhas))/$total passaram"
[ "$falhas" -eq 0 ]
