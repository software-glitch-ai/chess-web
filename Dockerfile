FROM python:3.12-slim

WORKDIR /app

RUN apt-get update && apt-get install -y --no-install-recommends libstdc++6 \
    && rm -rf /var/lib/apt/lists/*

COPY chess_gui.py .
COPY chess_engine .

RUN chmod +x /app/chess_engine

ENV CHESS_ENGINE=/app/chess_engine
ENV NO_BROWSER=1

CMD ["python", "chess_gui.py"]