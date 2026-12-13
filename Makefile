# Makefile do ARA 399 — Tipos homotópicos e fundamentos em Idris 2.

.PHONY: build test demo grafico serve clean

build:
	./bin/ara399 --version

test:
	sh tests/testes.sh

demo:
	./bin/ara399 demo

grafico:
	./bin/ara399 grafico > assets/grafico.svg

serve:
	python3 src/web.py 3990

clean:
	rm -rf build
